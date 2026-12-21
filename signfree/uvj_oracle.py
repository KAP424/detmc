"""Independent 16-state CAR verification for the v2 U-V-XYZ density channels.

Never used to accept a Lean certificate and never imports the exact searchers:
the physical interaction, the decoupled rewrite and every HS generator are
rebuilt here directly from the CAR anticommutation relations, following the
frozen interface and phase table in docs/uvj-spec.md.

One rung, all 16 occupations.  For each random path the grand-canonical
determinant det(I+B) is compared against a trace of *ordered many-body
exponentials* built via CAR.  This is intentionally not a stabilized
low-temperature DQMC sampler, and a pass here is numerical evidence, not a
proof of the underlying sign statement.

Public interface (docs/uvj-spec.md):
    check_channel(u, v, j, t_perp, d, a, b, c, e, number_shift, *,
                  seed=17, samples=16, slices=4, dt=0.125)

with lowercase ``c, e`` the nonnegative density coefficients (sum and
difference channels), ``d`` the Kramers class tag (dx,dy,dz) with
d1*d2*d3 = +1, and ``number_shift`` the one-body correction lambda.
"""

import numpy as np
from scipy.linalg import expm
from scipy.special import roots_hermitenorm

_CLASSES = {(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)}


def _annihilator(mode):
    op = np.zeros((16, 16), dtype=complex)
    bit = 1 << mode
    for ket in range(16):
        if ket & bit:
            parity = bin(ket & (bit - 1)).count('1') % 2
            op[ket ^ bit, ket] = (-1) ** parity
    return op


def _exp_factor(h):
    """Pre-diagonalize a Hermitian generator; not the ordered product."""
    vals, vecs = np.linalg.eigh(h)
    return lambda z: (vecs * np.exp(z * vals)) @ vecs.conj().T


def check_channel(u, v, j, t_perp, d, a, b, c, e, number_shift, *,
                  seed=17, samples=16, slices=4, dt=0.125):
    if samples < 1 or slices < 1 or dt <= 0:
        raise ValueError('Positive path count, slice count and step required')
    if tuple(d) not in _CLASSES:
        raise ValueError('Unknown Kramers class')
    u, v, t_perp = float(u), float(v), float(t_perp)
    c, e, number_shift = float(c), float(e), float(number_shift)
    j, a, b = (np.asarray(vec, dtype=float) for vec in (j, a, b))
    if any(x.shape != (3,) for x in (j, a, b)):
        raise ValueError('Expected three axes')
    if c < 0 or e < 0:
        raise ValueError('density_sign: density squares require C, E >= 0')
    err = {}

    def compare(name, actual, expected):
        residual = (np.linalg.norm(actual - expected) /
                    max(1., np.linalg.norm(expected)))
        if not np.isfinite(residual) or residual > 1e-9:
            raise ValueError('{} residual {:.4g}; failed or numerically '
                             'ill-conditioned'.format(name, residual))
        err[name] = max(err.get(name, 0.), float(residual))

    def close(name, actual, expected):
        if not np.isfinite(actual) or abs(actual - expected) > 1e-9:
            raise ValueError('{}: got {:.12g}, expected {:.12g}'.format(
                name, actual, expected))
        err[name] = 0.

    # Coefficient matching of docs/uvj-spec.md: the decoupled Hamiltonian
    # lambda*N + sum(A*Sigma^2 - B*Delta^2) - C*N^2 + E*L^2 must equal
    # U*D + V*M + sum(J*S1.S2) exactly; these scalar identities are its
    # N-, D-, M- and S1kS2k-coefficients in compressed form.
    close('density_match', v, -2 * (c + e))
    close('spin_match', float(np.max(np.abs(2 * (a + b) - j))), 0.)
    close('number_shift', number_shift, u / 2 + 2 * (c - e))
    close('bias_match', float(np.sum(b - a)), 2 * (u + 2 * (c - e)))

    eye = np.eye(2, dtype=complex)
    x = np.array([[0, 1], [1, 0]], dtype=complex)
    y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    z = np.diag([1., -1.])
    rotations = {(1, 1, 1): np.kron(x, 1j * y), (1, -1, -1): np.kron(1j * y, z),
                 (-1, 1, -1): np.kron(1j * y, eye), (-1, -1, 1): np.kron(1j * y, x)}
    r = rotations[tuple(d)]
    compare('kramers', r @ r.conj(), -np.eye(4))

    hop = np.kron(x, eye)
    k0 = -t_perp * hop + number_shift * np.eye(4)
    compare('kinetic', r @ k0.conj(), k0 @ r)

    carr = [_annihilator(i) for i in range(4)]
    bil = np.array([[carr[i].conj().T @ carr[j] for j in range(4)]
                    for i in range(4)])

    def lift(k):
        return np.einsum('ij,ijab->ab', k, bil)

    n = [bil[i, i] for i in range(4)]
    n_op = lift(np.eye(4))
    d_op = n[0] @ n[1] + n[2] @ n[3]
    m_op = (n[0] + n[1]) @ (n[2] + n[3])
    target = u * d_op + v * m_op
    rewrite = number_shift * n_op
    factors = []
    nodes, weights = roots_hermitenorm(24)

    def square_channel(g, op):
        """Kramers phase check, one-square Gaussian identity, HS factor."""
        nonlocal rewrite
        full = lift(op)
        rewrite = rewrite + g * (full @ full)
        if g:
            alpha = np.sqrt(complex(-2 * dt * g))
            compare('field', r @ (alpha * op).conj(), (alpha * op) @ r)
            one, many = _exp_factor(op), _exp_factor(full)
            moment = sum(w * many(alpha * s)
                         for w, s in zip(weights, nodes)) / np.sqrt(2 * np.pi)
            compare('single_square_hs', moment, expm(-dt * g * (full @ full)))
            factors.append((alpha, one, many))

    for axis, sigma in enumerate((x, y, z)):
        s1 = np.kron((eye + z) / 2, sigma / 2)
        s2 = np.kron((eye - z) / 2, sigma / 2)
        target = target + j[axis] * (lift(s1) @ lift(s2))
        square_channel(a[axis], s1 + s2)
        square_channel(-b[axis], s1 - s2)
    # density channels carry no 1/2 (docs/uvj-spec.md); their operator
    # squares enter `rewrite` through the same accumulator.
    square_channel(-c, np.eye(4))
    square_channel(e, np.kron(z, eye))
    compare('fock_rewrite', rewrite, target)

    # There is no exp(-dt * sum of noncommuting squares) equality at finite dt.
    rng = np.random.default_rng(seed)
    e1, e16 = expm(-dt * k0), expm(-dt * lift(k0))
    minimum = float('inf')
    for _ in range(samples):
        prod, fock = np.eye(4), np.eye(16)
        for _ in range(slices):
            prod, fock = prod @ e1, fock @ e16
            for alpha, one, many in factors:
                field = alpha * rng.standard_normal()
                prod, fock = prod @ one(field), fock @ many(field)
        det = np.linalg.det(np.eye(4) + prod)
        compare('trace_vs_det', det, np.trace(fock))
        compare('real_nonnegative', det, max(0., det.real))
        minimum = min(minimum, float(det.real))
    return {'seed': seed, 'samples': samples, 'slices': slices, 'dt': dt,
            'min_real_det': minimum, 'max_residuals': err}
