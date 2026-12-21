"""Independent finite-size checks, never used to accept a Lean certificate.

One rung, all 16 occupations. For each path compare the grand-canonical
determinant against a trace of *ordered many-body exponentials* built via CAR.
This is intentionally not a stabilized low-temperature DQMC sampler.
"""

import numpy as np
from scipy.linalg import expm
from scipy.special import roots_hermitenorm


def _annihilator(mode):
    op = np.zeros((16, 16), dtype=complex)
    bit = 1 << mode
    for ket in range(16):
        if ket & bit:
            parity = bin(ket & (bit - 1)).count('1') % 2
            op[ket ^ bit, ket] = (-1) ** parity
    return op


def _exp_factor(h):
    """Pre-diagonalize a Hermitian generator, not the ordered product."""
    vals, vecs = np.linalg.eigh(h)
    return lambda z: (vecs * np.exp(z * vals)) @ vecs.conj().T


def check_channel(u, j, t_perp, d, a, b, *, seed=17, samples=16, slices=4, dt=0.125):
    if samples < 1 or slices < 1 or dt <= 0:
        raise ValueError('Positive path count, slice count and step required')
    u, t_perp = float(u), float(t_perp)
    j, a, b = (np.asarray(vec, dtype=float) for vec in (j, a, b))
    if any(v.shape != (3,) for v in (j, a, b)):
        raise ValueError('Expected three axes')
    eye = np.eye(2, dtype=complex)
    x = np.array([[0, 1], [1, 0]], dtype=complex)
    y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    z = np.diag([1., -1.])
    rotations = {(1, 1, 1): np.kron(x, 1j * y), (1, -1, -1): np.kron(1j * y, z),
                 (-1, 1, -1): np.kron(1j * y, eye), (-1, -1, 1): np.kron(1j * y, x)}
    if tuple(d) not in rotations:
        raise ValueError('Unknown Kramers class')
    r = rotations[tuple(d)]
    err = {}

    def compare(name, actual, expected):
        residual = np.linalg.norm(actual - expected) / max(1., np.linalg.norm(expected))
        if not np.isfinite(residual) or residual > 1e-9:
            raise ValueError('{} residual {:.4g}; failed or numerically ill-conditioned'.format(name, residual))
        err[name] = max(err.get(name, 0.), float(residual))

    c = [_annihilator(i) for i in range(4)]
    bilinears = np.array([[ci.conj().T @ cj for cj in c] for ci in c])

    def lift(k):
        return np.einsum('ij,ijab->ab', k, bilinears)

    compare('kramers', r @ r.conj(), -np.eye(4))
    k0 = -t_perp * np.kron(x, eye) + (u / 2) * np.eye(4)
    compare('kinetic', r @ k0.conj(), k0 @ r)
    n = [bilinears[i, i] for i in range(4)]
    target = u * (n[0] @ n[1] + n[2] @ n[3])
    rewrite = u / 2 * sum(n)
    factors = []
    nodes, weights = roots_hermitenorm(24)
    for axis, sigma in enumerate((x, y, z)):
        s1 = np.kron((eye + z) / 2, sigma / 2)
        s2 = np.kron((eye - z) / 2, sigma / 2)
        target += j[axis] * (lift(s1) @ lift(s2))
        for g, op in ((a[axis], s1 + s2), (-b[axis], s1 - s2)):
            full = lift(op)
            rewrite += g * (full @ full)
            if not g:
                continue
            # Choose the phase from the coefficient alone, independently of d.
            alpha = np.sqrt(complex(-2 * dt * g))
            compare('field', r @ (alpha * op).conj(), (alpha * op) @ r)
            one, many = _exp_factor(op), _exp_factor(full)
            moment = sum(w * many(alpha * s) for w, s in zip(weights, nodes)) / np.sqrt(2 * np.pi)
            compare('single_square_hs', moment, expm(-dt * g * (full @ full)))
            factors.append((alpha, one, many))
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
