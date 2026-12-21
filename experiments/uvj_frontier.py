"""Exact replay of docs/uvj-frontier.md, using the existing 16-state CAR oracle.

Run from the project root: python -m experiments.uvj_frontier.  These are
constructive witnesses, not a numerical search or a literature priority test.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations

from experiments.uvj_gram import (
    BASIS4, D_OP, HOP4, M_OP, N_OP, SS, eps, lift, padd, pconj, pdag, peq,
    peye, pkron, pmul, pneg, pscale, psub, s0, sx, sz,
)


def times_i(m):
    return pneg(m)[1], m[0]


I4 = peye(4)
RP = pkron(s0(), eps())
R0 = pkron(sx(), eps())


def conjugate(u, a):
    return pmul(pmul(u, a), pdag(u))


def invariant(r, a):
    return peq(pmul(r, pconj(a)), pmul(a, r))


def intertwines(g, r, s):
    return peq(pmul(g, r), pmul(s, pconj(g)))


def exact(x):
    if isinstance(x, (bool, float)):
        raise TypeError("use exact rational values")
    return F(x)


@dataclass(frozen=True)
class Model:
    u: F
    v: F
    j: tuple

    def __post_init__(self):
        object.__setattr__(self, 'u', exact(self.u))
        object.__setattr__(self, 'v', exact(self.v))
        object.__setattr__(self, 'j', tuple(map(exact, self.j)))
        if len(self.j) != 3:
            raise ValueError('three exchange axes required')

    def interaction(self):
        result = padd(pscale(D_OP, self.u), pscale(M_OP, self.v))
        for j, ss in zip(self.j, SS):
            result = padd(result, pscale(ss, j))
        return result

    def levels(self):
        s = sum(self.j)
        return ((self.u, self.u, self.v - s / 4) +
                tuple(self.v + s / 4 - j / 2 for j in self.j))

    def kramers_slacks(self):
        """Both must be negative for strict separation at nonzero transverse hopping."""
        m, s = min(self.j), sum(self.j)
        ray = min(m - 4 * self.v, s - max(self.j),
                  s - 4 * self.v - 8 * max(0, self.v, -m / 4) - 4 * abs(self.u))
        ordinary = -4 * self.u - 4 * abs(self.v) - sum(map(abs, self.j))
        return ray, ordinary


@lru_cache(maxsize=16)
def square(index):
    q = lift(BASIS4[index])
    return pmul(q, q)


@dataclass(frozen=True)
class Witness:
    model: Model
    symmetry: str
    shift: F
    # Pauli index i = 4*layer + spin; signed coefficient w of Q_i²/2 in H.
    terms: tuple

    def operator(self):
        h = pscale(N_OP, self.shift)
        for i, w in self.terms:
            h = padd(h, pscale(square(i), F(w) / 2))
        return h

    def fields_ok(self):
        for i, w in self.terms:
            if not w:
                continue
            a = times_i(BASIS4[i]) if w > 0 else BASIS4[i]
            if self.symmetry in ('gap', 'edge'):
                eta = pneg(HOP4) if self.symmetry == 'gap' else I4
                if not (peq(a, pconj(a)) and peq(pmul(pdag(a), eta), pneg(pmul(eta, a)))):
                    return False
            elif not invariant({'P': RP, '0': R0}[self.symmetry], a):
                return False
        return True

    def margin(self, t, mu, emin, emax):
        """Spectral test given the exact extrema of K_parallel without -mu I."""
        t, mu, emin, emax = map(exact, (t, mu, emin, emax))
        lo, hi = emin - mu + self.shift, emax - mu + self.shift
        if emin > emax:
            raise ValueError('bad band edges')
        if self.symmetry == 'gap':
            return t - max(abs(lo), abs(hi))
        if self.symmetry == 'edge':
            return max(lo, -hi) - abs(t)
        raise ValueError('no spectral constraint in either Kramers cone')


def ordinary(m):
    r = -m.u - sum(map(abs, m.j)) / 4
    if r < abs(m.v):
        raise ValueError('outside ordinary TR')
    terms = [(0, (m.v - r) / 2), (12, (-m.v - r) / 2)]
    for k, j in enumerate(m.j, 1):
        terms.extend([(k, (abs(j) + j) / 8), (12 + k, (abs(j) - j) / 8)])
    return Witness(m, 'P', m.u / 2 + r, tuple(terms))


def gap(m):
    x, y, z = m.j
    if min(m.v, x, y, z) < 0 or 4 * (m.u + m.v) != x - y + z:
        raise ValueError('outside four-square gap family')
    return Witness(m, 'gap', m.u / 2 + m.v,
                   ((12, -m.v), (13, -x / 4), (2, y / 4), (15, -z / 4)))


def edge(m):
    x, y, z = (j / 4 for j in m.j)
    if -m.u < abs(y) or -m.v < abs(x) + abs(z):
        raise ValueError('outside six-square real orthogonal family')
    c = (-m.v + x + z) / 2
    return Witness(m, 'edge', m.u / 2 + m.v,
                   ((2, (-m.u + y) / 2), (14, (-m.u - y) / 2),
                    (6, c), (8, -m.v - c), (9, c - x), (11, c - z)))


def triplet_check(k, j, ell):
    """Axes are one-based. G is the layer swap iX on the spin-ell + eigenspace."""
    js = tuple(4 * (int(i == j) - int(i == k)) for i in (1, 2, 3))
    jt = tuple(-4 if i == k else 4 for i in (1, 2, 3))
    src = Witness(Model(-2, 0, js), 'P', -1, ((j, 1), (12 + k, 1)))
    dst = Witness(Model(0, -1, jt), '0', -1, ((4 + k, 1), (8 + k, 1)))
    g = pscale(padd(psub(I4, BASIS4[ell]), times_i(padd(HOP4, BASIS4[4 + ell]))), F(1, 2))
    x = conjugate(g, BASIS4[j])
    # Also check the alternative single-square rotation (sqrt(2) cleared).
    u = padd(I4, times_i(BASIS4[4 + k]))
    return (peq(pmul(g, pdag(g)), I4) and peq(conjugate(g, HOP4), HOP4)
            and intertwines(g, RP, times_i(R0))
            and any(peq(x, pscale(BASIS4[4 + k], s)) for s in (-1, 1))
            and peq(conjugate(g, BASIS4[12 + k]), BASIS4[8 + k])
            and invariant(R0, u)
            and peq(conjugate(u, BASIS4[12]), pscale(BASIS4[8 + k], 2))
            and src.fields_ok() and dst.fields_ok()
            and sorted(src.model.levels()) == sorted(dst.model.levels())
            and peq(src.operator(), src.model.interaction())
            and peq(dst.operator(), dst.model.interaction()))


def exterior(b):
    """Second exterior power as a matrix of 2-by-2 minors (i<j)."""
    pairs = list(combinations(range(4), 2))
    a, c = b

    def product(i, j, p, q, k):
        if k == 0:
            return a[i][p] * a[j][q] - c[i][p] * c[j][q]
        return a[i][p] * c[j][q] + c[i][p] * a[j][q]

    return tuple([[product(i, j, p, q, k) - product(i, j, q, p, k)
                   for p, q in pairs] for i, j in pairs] for k in range(2))


def wedge_check(m):
    """Check the six energies, Kramers reflections and the closure trace identity."""
    # Kramers two-forms in order D+, iD-, iS, Tx, iTy, Tz (norm sqrt(2)).
    rs = (RP, times_i(pkron(sz(), eps())), times_i(R0), pkron(eps(), sz()),
          times_i(pkron(eps(), s0())), pkron(eps(), sx()))
    pairs = list(combinations(range(4), 2))
    basis = tuple([[r[k][i][j] for r in rs] for i, j in pairs] for k in range(2))
    occ = [(1 << i) + (1 << j) for i, j in pairs]
    h = tuple([[a[i][j] for j in occ] for i in occ] for a in m.interaction())
    if not peq(pmul(pdag(basis), basis), pscale(peye(6), 2)):
        return False
    if not peq(pmul(h, basis), tuple([[x * e for x, e in zip(row, m.levels())]
                                     for row in b] for b in basis)):
        return False
    for pos, r in enumerate(rs):
        diag = tuple([[x if i == pos else -x for i, x in enumerate(row)]
                      for row in b] for b in basis)
        if not peq(pmul(exterior(r), pconj(basis)), diag):
            return False
    a = padd(pscale(I4, 2), padd(BASIS4[13], times_i(BASIS4[2])))
    rvec = tuple([[b[i][j]] for i, j in pairs] for b in R0)
    prod = pmul(pmul(a, pdag(a)), R0)
    return invariant(R0, a) and peq(pmul(exterior(a), rvec),
                                    tuple([[b[i][j]] for i, j in pairs] for b in prod))


GAP = Model(F(1, 4), 1, (2, 1, 4))
EDGE = Model(-1, -2, (-4, 1, 2))


def main():
    for w in (ordinary(Model(-5, 1, (-2, 4, 6))), gap(GAP), edge(EDGE)):
        if not (w.fields_ok() and peq(w.operator(), w.model.interaction()) and wedge_check(w.model)):
            raise RuntimeError(w)
        print(w.symmetry, 'shift', w.shift, 'Kramers slacks', *w.model.kramers_slacks())
    print('gap / empty / full margins on the negative triangle:',
          gap(GAP).margin(4, F(17, 8), -2, 1), edge(EDGE).margin(F(1, 2), -6, -2, 1),
          edge(EDGE).margin(F(1, 2), 0, -2, 1))
    if not all(triplet_check(*indices) for indices in permutations((1, 2, 3))):
        raise RuntimeError('bad kinetic-preserving conjugation')
    print('All six triplet conjugations and the 16-state CAR identities checked exactly.')


if __name__ == '__main__':
    main()
