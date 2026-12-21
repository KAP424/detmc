# -*- coding: utf-8 -*-
"""Mixed Fierz / Gram channel exploration for the two-layer U-V-XYZ rung
(t8 deliverable, corrected per tasks t13 and t14).

Corrections applied in this revision
  * Direction canonicalisation: repeated indices merged, zero coefficients
    dropped, common integer scale removed.  Dictionary entries are now
    labelled 'single' (one canonical direction), 'forced-pair' (two diagonal
    squares tied by one weight whose members are NOT usable singles), and
    'probe-mixed' ((a+b) or (a-b) of two same-sign Pauli bilinears - a true
    multi-component rank-one direction).  All rnd1/rnd2 entries of the
    previous revision turned out to be scaled singles or tied pairs of
    usable singles (redundant) and have been removed; the claimed "new clean
    mixed rays" of docs/uvj-gram.md were misreadings and are retracted.
  * A targeted mixed probe IS now included: same-sign Pauli pairs (a, b)
    contribute BOTH columns (a+b)^2 and (a-b)^2; their nonnegative
    combination can cancel non-target residual in the full 16-state matrix.
    If the net cross term vanishes (equal weights), the combination equals
    the diagonal representation 2a^2+2b^2; unequal weights are genuine mixed
    Gram.  Every reported witness is verified exactly on the full channel
    including the one-body term, and its mixed usage is reported honestly
    (zero valid mixed usage is recorded as zero; no general no-go claim).
  * Counting: rows vs unique targets, feasible rows, exact rows, and the
    unique count OUTSIDE the eight-square union (rows covered by any class,
    e.g. (2,-1,(2,-1,-1)) in class1, are never counted as outside).  Each
    printed row states its per-class t_perp; the LP is interaction-level
    (t-independent), kinetic compatibility gates class!=0 at t!=0.
  * Wu-Zhang labelling follows docs/uvj-literature.md Eq. (67):
    V - J/4 <= U <= V + 3J/4 and U + 3V <= 3J/4, all three slacks >= 0 with
    at least one equality = boundary, restricted to class0 same-axis targets;
    self-check on (1,1,16/3) is asserted.
  * LP statuses other than 0 (optimal) / 2 (infeasible) are reported as
    undetermined/errored rows, never silently treated as infeasible.
  * exact_ok and exact_channel_check reject negative weights; the exact
    reconstruction solves on the float support (handling all-zero L rows)
    instead of a fixed rank-6 enumeration.

Trust boundaries (unchanged): positive hits are candidates only, never
Lean-accepted; numerical non-solutions are not exclusion proofs; grid
agreement is not a general proof.  Self-contained, imports nothing from
signfree; prints one report, writes no files.

t14 additions/fixes (bounded revision):
  * The targeted mixed probe of the dictionary keeps its single-column
    diagnostic role ONLY: a direction whose own square carries non-target
    residual is dropped without any cross-column cancellation.  It must not
    be read as a joint search.  The actual joint search is the NEW class0
    full-matrix LP (build_joint_columns / joint_lp_solve): all 16 primitive
    Pauli single squares plus both (a+-b)^2 columns of every same-parity pair
    (60 pairs -> 120 columns, residual columns retained), signs comm->-w /
    anticomm->+w, one unconstrained N shift; A_eq is the flattened
    real/imaginary part of each 16x16 matrix with all-zero rows removed, and
    no per-column entry-signature prescreening happens.
  * Fraction regression for the captain-verified mixed identity at
    (U,V,J,t)=(1,-1,(4,4,4),1/2), lambda=-1/2:
    16(H_int+N/2) = 6 O12^2 - 6 O15^2 + 5(O1+O2)^2 + (O5+O6)^2 + (O9+O10)^2
    - 3(O13-O14)^2 with O_i = lift(BASIS4[i]); every pair cross operator is
    nonzero, the Gram off-diagonals are nonzero, but the weighted sum of the
    four cross operators vanishes, so the mixed witness is an alternative
    representation of an already-covered target, not a region extension.
  * Statistics separate feasible/exact (row x class) CELLS from rows and
    unique targets; exact candidates are labelled union-covered /
    WZ-inside-or-boundary / WZ-outside / unclassified; t_perp stays per class.
  * Report fixes: the path-diagnostics header now prints the targets it
    actually diagnoses; the vacuous `assert ... or True` is gone; WZ labels
    are n/a(non-class0) outside class0; phi_conj uses the documented
    Gamma^dagger B(M) Gamma = B(Phi M Phi^dagger) direction.
"""
from fractions import Fraction as F
import itertools
import numpy as np
from scipy.optimize import linprog

SEED = 17

# --------------------------------------------------------------------------
# exact complex matrices as (Re, Im) pairs of Fraction matrices
# --------------------------------------------------------------------------

def zmat(n, m=None):
    m = n if m is None else m
    return [[F(0) for _ in range(m)] for _ in range(n)]


def preal(A):
    return (A, zmat(len(A), len(A[0])))


def peye(n):
    return ([[F(1) if i == j else F(0) for j in range(n)] for i in range(n)],
            zmat(n))


def padd(A, B):
    ar, ai = A; br, bi = B
    return ([[ar[i][j] + br[i][j] for j in range(len(ar[0]))]
             for i in range(len(ar))],
            [[ai[i][j] + bi[i][j] for j in range(len(ar[0]))]
             for i in range(len(ar))])


def psub(A, B):
    return padd(A, pneg(B))


def pneg(A):
    ar, ai = A
    return ([[-x for x in row] for row in ar],
            [[-x for x in row] for row in ai])


def pscale(A, s):
    ar, ai = A
    return ([[s * x for x in row] for row in ar],
            [[s * x for x in row] for row in ai])


def pmul(A, B):
    ar, ai = A; br, bi = B
    n, m, p = len(ar), len(br), len(br[0])
    return ([[sum(ar[i][k] * br[k][j] - ai[i][k] * bi[k][j] for k in range(m))
              for j in range(p)] for i in range(n)],
            [[sum(ar[i][k] * bi[k][j] + ai[i][k] * br[k][j] for k in range(m))
              for j in range(p)] for i in range(n)])


def pkron(A, B):
    (ar, ai), (br, bi) = A, B
    na, ma = len(ar), len(ar[0]); nb, mb = len(br), len(br[0])
    cr = [[F(0)] * (ma * mb) for _ in range(na * nb)]
    ci = [[F(0)] * (ma * mb) for _ in range(na * nb)]
    for i in range(na):
        for j in range(ma):
            a, b = ar[i][j], ai[i][j]
            for p in range(nb):
                for q in range(mb):
                    cr[i * nb + p][j * mb + q] = a * br[p][q] - b * bi[p][q]
                    ci[i * nb + p][j * mb + q] = a * bi[p][q] + b * br[p][q]
    return (cr, ci)


def pdag(A):
    ar, ai = A
    m, n = len(ar), len(ar[0])
    return ([[ar[j][i] for j in range(m)] for i in range(n)],
            [[-ai[j][i] for j in range(m)] for i in range(n)])


def pconj(A):
    ar, ai = A
    return (ar, [[-x for x in row] for row in ai])


def peq(A, B):
    ar, ai = A; br, bi = B
    return all(ar[i][j] == br[i][j] and ai[i][j] == bi[i][j]
               for i in range(len(ar)) for j in range(len(ar[0])))


def p2np(A):
    ar, ai = A
    return np.array([[complex(float(ar[i][j]), float(ai[i][j]))
                      for j in range(len(ar[0]))] for i in range(len(ar))],
                    dtype=complex)


def s0(): return peye(2)
def sx(): return preal([[F(0), F(1)], [F(1), F(0)]])
def sy(): return (zmat(2), [[F(0), F(-1)], [F(1), F(0)]])
def sz(): return preal([[F(1), F(0)], [F(0), F(-1)]])
def p1(): return preal([[F(1), F(0)], [F(0), F(0)]])
def p2(): return preal([[F(0), F(0)], [F(0), F(1)]])
def eps(): return preal([[F(0), F(1)], [F(-1), F(0)]])

SPIN = [sx(), sy(), sz()]
TAU = [s0(), sx(), sy(), sz()]

# --------------------------------------------------------------------------
# Fock space (16 dim) from CAR; mode = 2*layer + spin
# --------------------------------------------------------------------------

def annihilator(mode):
    rows = [[F(0)] * 16 for _ in range(16)]
    bit = 1 << mode
    for ket in range(16):
        if ket & bit:
            parity = bin(ket & (bit - 1)).count('1') % 2
            rows[ket ^ bit][ket] = F(-1 if parity else 1)
    return rows


CANN = [annihilator(i) for i in range(4)]
CPAI = [[[CANN[i][j][k] for j in range(16)] for k in range(16)]
        for i in range(4)]
BIL = [[pmul(preal(CPAI[i]), preal(CANN[j])) for j in range(4)]
       for i in range(4)]


def lift(M):
    mr, mi = M
    acc_r, acc_i = zmat(16), zmat(16)
    for i in range(4):
        for j in range(4):
            if mr[i][j] == 0 and mi[i][j] == 0:
                continue
            br, _ = BIL[i][j]
            rar, rai = mr[i][j], mi[i][j]
            for a in range(16):
                row_r, row_i, brow = acc_r[a], acc_i[a], br[a]
                for b in range(16):
                    v = brow[b]
                    if v:
                        row_r[b] += rar * v
                        row_i[b] += rai * v
    return (acc_r, acc_i)


HOP4 = pkron(sx(), s0())
NF4 = peye(4)
LF4 = pkron(sz(), s0())
BASIS4 = [pkron(TAU[a], SPIN[b - 1] if b else s0())
          for a in range(4) for b in range(4)]
BASIS_NAME = ['tau%s|sig%s' % ('0xyz'[a], '0xyz'[b])
              for a in range(4) for b in range(4)]

N_OP = lift(NF4)
n_mode = [BIL[k][k] for k in range(4)]
n1 = padd(n_mode[0], n_mode[1])
n2 = padd(n_mode[2], n_mode[3])
M_OP = pmul(n1, n2)
D_OP = padd(pmul(n_mode[0], n_mode[1]), pmul(n_mode[2], n_mode[3]))
S1 = [lift(pkron(p1(), pscale(SPIN[k], F(1, 2)))) for k in range(3)]
S2 = [lift(pkron(p2(), pscale(SPIN[k], F(1, 2)))) for k in range(3)]
SS = [pmul(S1[k], S2[k]) for k in range(3)]
I_OP = peye(16)

SPAN_BASIS = [I_OP, N_OP, M_OP, D_OP, n1, n2, SS[0], SS[1], SS[2]]
SPAN_COLS = []
for _B in SPAN_BASIS:
    _r, _ = _B
    SPAN_COLS.append([x for row in _r for x in row])


def _exact_solve(columns, y):
    n, m = len(y), len(columns)
    A = [[columns[k][i] for k in range(m)] + [y[i]] for i in range(n)]
    row = 0
    piv = []
    for col in range(m):
        pr = None
        for r in range(row, n):
            if A[r][col] != 0:
                pr = r
                break
        if pr is None:
            continue
        A[row], A[pr] = A[pr], A[row]
        inv = F(1) / A[row][col]
        A[row] = [x * inv for x in A[row]]
        for r in range(n):
            if r != row and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [a - fac * b for a, b in zip(A[r], A[row])]
        piv.append(col)
        row += 1
        if row == n:
            break
    for r in range(row, n):
        if A[r][m] != 0:
            return None
    coeffs = [F(0)] * m
    for idx, col in enumerate(piv):
        coeffs[col] = A[idx][m]
    return coeffs


def exact_span_coeffs(O):
    r, i = O
    y = [x for row in r for x in row]
    im = [x for row in i for x in row]
    if any(x != 0 for x in im):
        return None
    return _exact_solve(SPAN_COLS, y)


def float_span_residual(O):
    # SPAN_COLS are real. A complex column can have its real part entirely in
    # the span and still have a nonzero orthogonal imaginary component.
    y = p2np(O).ravel()
    A = np.array([[float(c[i]) for c in SPAN_COLS] for i in range(256)])
    coef, *_ = np.linalg.lstsq(A, y.real, rcond=None)
    return float(np.linalg.norm(A @ coef - y) / max(1., np.linalg.norm(y)))


# --------------------------------------------------------------------------
# Kramers classes
# --------------------------------------------------------------------------

CLASSES = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
CLASS_NAME = {(1, 1, 1): 'class0', (1, -1, -1): 'class1',
              (-1, 1, -1): 'class2', (-1, -1, 1): 'class3'}
T_PERP = {(1, 1, 1): F(1, 2), (1, -1, -1): F(0), (-1, 1, -1): F(0),
          (-1, -1, 1): F(0)}          # explicit per-class kinetic value


def R_of(d):
    e = eps()
    if d == (1, 1, 1):
        return pkron(sx(), e)
    if d == (1, -1, -1):
        return pkron(e, sz())
    if d == (-1, 1, -1):
        return pkron(e, s0())
    if d == (-1, -1, 1):
        return pkron(e, sx())
    raise ValueError(d)


def kramers_rel(R, M):
    rmp = pmul(R, pconj(M))
    mr = pmul(M, R)
    if peq(rmp, mr):
        return 'comm'
    if peq(rmp, pneg(mr)):
        return 'anticomm'
    return None


def hop_compatible(d, t_perp):
    R = R_of(d)
    return t_perp == 0 or peq(pmul(R, pconj(HOP4)), pmul(HOP4, R))


# --------------------------------------------------------------------------
# entries: single / forced-pair / probe-mixed
# --------------------------------------------------------------------------

def entry_operator(directions):
    S = None
    for v in directions:
        L = lift(v)
        O = pmul(L, L)
        S = O if S is None else padd(S, O)
    return S


def entry_signature(directions):
    coeffs = exact_span_coeffs(entry_operator(directions))
    if coeffs is None:
        return None
    const, cn, cv, cd, cn1, cn2 = coeffs[:6]
    if const != 0:
        return None
    a_lin = cn + (cn1 + cn2) / 2
    b_lin = (cn1 - cn2) / 2
    return (cd, cv, coeffs[6], coeffs[7], coeffs[8], a_lin, b_lin)


def canonical_direction(coeffs_by_index):
    """Merge repeated indices, drop zeros, remove the common integer scale.
    Returns a dict {index: nonzero coeff} with gcd 1, or None if empty."""
    merged = {}
    for i, c in coeffs_by_index:
        if c == 0:
            continue
        merged[i] = merged.get(i, F(0)) + c
    merged = {i: c for i, c in merged.items() if c != 0}
    if not merged:
        return None
    g = 0
    for c in merged.values():
        g = abs(c.numerator)
        break
    from math import gcd
    for c in merged.values():
        g = gcd(g, abs(c.numerator))
    if g > 1:
        merged = {i: c / g for i, c in merged.items()}
    return merged


def build_dictionary(d, probe=True):
    """Dictionary for one class.  Kinds:
       'single'      one canonical direction, square clean;
       'forced-pair' two diagonal squares tied by one weight, at least one
                     member NOT usable alone (singlet/triplet pairs);
       'probe-mixed' (a+b) or (a-b) of two same-sign basis bilinears: a true
                     multi-component rank-one direction; individually it may
                     carry non-target residual, which is allowed to cancel
                     across columns in the full 16-state check.
    Scaled duplicates and tied pairs of usable singles are dropped as
    redundant (they cannot change LP feasibility)."""
    R = R_of(d)
    rel = [kramers_rel(R, M) for M in BASIS4]
    entries = []
    single_clean = {}

    def add(kind, name, directions, sign, sig, extra=None):
        e = {'kind': kind, 'name': name, 'dirs': directions, 'sign': sign,
             'sig': sig}
        if extra:
            e.update(extra)
        entries.append(e)

    # clean singles (canonical: the basis rays themselves)
    for idx, M in enumerate(BASIS4):
        if rel[idx] is None:
            continue
        sig = entry_signature([M])
        if sig is None:
            continue
        single_clean[idx] = sig
        add('single', 'single:' + BASIS_NAME[idx], [M], rel[idx], sig)

    # forced pairs: tied diagonal squares with at least one junk member
    qx, qy = BASIS4[4], BASIS4[8]
    add('forced-pair', 'pair:singlet(Qx,Qy)', [qx, qy],
        rel[4], entry_signature([qx, qy]),
        {'members': [BASIS_NAME[4], BASIS_NAME[8]]})
    for k in range(3):
        ka, kb = 5 + k, 9 + k                # tau x|sig_k, tau y|sig_k
        add('forced-pair', 'pair:triplet%s' % 'xyz'[k],
            [BASIS4[ka], BASIS4[kb]], rel[ka],
            entry_signature([BASIS4[ka], BASIS4[kb]]),
            {'members': [BASIS_NAME[ka], BASIS_NAME[kb]]})

    # targeted mixed probe: same-sign Pauli pairs (a, b) -> columns (a+-b).
    # SINGLE-COLUMN DIAGNOSTIC ONLY: a direction whose own full square
    # carries non-target residual is dropped here WITHOUT any cross-column
    # cancellation, so this probe is not a joint search (the joint search is
    # build_joint_columns / joint_lp_solve, which keeps residual columns).
    # For each pair we also record whether the cross anticommutator operator
    # is clean, documenting why probes survive.
    n_probe = 0
    n_cross_clean = 0
    n_pairs = 0
    if probe:
        for sign_want in ('comm', 'anticomm'):
            idxs = [i for i in range(16) if rel[i] == sign_want]
            for ia, ib in itertools.combinations(idxs, 2):
                n_pairs += 1
                La, Lb = lift(BASIS4[ia]), lift(BASIS4[ib])
                cross = padd(pmul(La, Lb), pmul(Lb, La))
                if exact_span_coeffs(cross) is not None:
                    n_cross_clean += 1
                plus = canonical_direction([(ia, F(1)), (ib, F(1))])
                minus = canonical_direction([(ia, F(1)), (ib, F(-1))])
                for tag, dir_coeffs in (('mix+', plus), ('mix-', minus)):
                    v = None
                    for i, c in dir_coeffs.items():
                        term = pscale(BASIS4[i], c)
                        v = term if v is None else padd(v, term)
                    if float_span_residual(entry_operator([v])) > 1e-9:
                        continue
                    sig = entry_signature([v])
                    if sig is None:
                        continue
                    name = 'probe%s:%s(%s,%s)' % (tag[0], sign_want[0],
                                                  BASIS_NAME[ia],
                                                  BASIS_NAME[ib])
                    add('probe-mixed', name, [v], sign_want, sig,
                        {'pair': (ia, ib), 'branch': tag})
                    n_probe += 1
    return entries, rel, {'pairs': n_pairs, 'cross_clean': n_cross_clean,
                          'columns_clean': n_probe}


# --------------------------------------------------------------------------
# LP: 6 equalities (U, V, Jx, Jy, Jz, L-linear balance)
# --------------------------------------------------------------------------

def lp_eq_matrix(entries):
    ne = len(entries)
    A = np.zeros((6, ne))
    for i, e in enumerate(entries):
        f = -1.0 if e['sign'] == 'comm' else 1.0
        sig = e['sig']
        A[0, i] = f * float(sig[0])
        A[1, i] = f * float(sig[1])
        for k in range(3):
            A[2 + k, i] = f * float(sig[2 + k])
        A[5, i] = f * float(sig[6])
    return A


def lp_solve_float(entries, target):
    """Returns (status_class, x) with status_class in
    'feasible' / 'infeasible' / 'undetermined'."""
    A = lp_eq_matrix(entries)
    U, V, J = target
    b = np.array([float(U), float(V), float(J[0]), float(J[1]),
                  float(J[2]), 0.0])
    res = linprog(np.zeros(len(entries)), A_eq=A, b_eq=b,
                  bounds=[(0, None)] * len(entries), method='highs')
    if res.status == 0:
        return 'feasible', (res.x if res.x is not None else None)
    if res.status == 2:
        return 'infeasible', None
    return 'undetermined', None


def _exact_rows(entries):
    rows = []
    for e in entries:
        f = F(-1) if e['sign'] == 'comm' else F(1)
        sig = e['sig']
        rows.append([f * sig[0], f * sig[1], f * sig[2], f * sig[3],
                     f * sig[4], f * sig[6]])
    return rows


def exact_ok(rows, g, tg):
    """Exact equality check; REJECTS negative weights."""
    if any(w < 0 for w in g):
        return False
    ne = len(g)
    for i in range(6):
        val = sum(rows[j][i] * g[j] for j in range(ne))
        if val != tg[i]:
            return False
    return True


def lp_exact_reconstruct(entries, target, x_float=None):
    """Exact nonnegative solution: snap the float witness, then solve on its
    support (handles all-zero L rows), then bounded subset enumeration."""
    ne = len(entries)
    rows = _exact_rows(entries)
    U, V, J = target
    tg = [U, V, J[0], J[1], J[2], F(0)]
    # drop all-zero coefficient rows (their target must vanish; else infeasible)
    active = []
    for i in range(6):
        if any(rows[j][i] != 0 for j in range(ne)):
            active.append(i)
        elif tg[i] != 0:
            return None
    def check(g):
        return exact_ok(rows, g, tg)

    if x_float is not None:
        for den in (6, 12, 24, 48, 96, 192, 384):
            x, snapped = [], True
            for v in x_float:
                scaled = float(v) * den
                num = int(round(scaled))
                if abs(scaled - num) > 1e-6 * max(1., abs(scaled)):
                    snapped = False
                    break
                x.append(F(num, den))
            if snapped and check(x):
                return x
        # support solve: exact system on the nonzero float coordinates
        support = [j for j in range(ne) if float(x_float[j]) > 1e-9]
        if support:
            k = len(support)
            A = [[rows[j][i] for j in support] + [tg[i]] for i in active]
            # Gauss on (len(active)) x (k+1); consistent -> unique/parametric
            r0 = 0
            piv = []
            m = len(A)
            for col in range(k):
                pr = None
                for r in range(r0, m):
                    if A[r][col] != 0:
                        pr = r
                        break
                if pr is None:
                    continue
                A[r0], A[pr] = A[pr], A[r0]
                inv = F(1) / A[r0][col]
                A[r0] = [v * inv for v in A[r0]]
                for r in range(m):
                    if r != r0 and A[r][col] != 0:
                        fac = A[r][col]
                        A[r] = [a - fac * b for a, b in zip(A[r], A[r0])]
                piv.append(col)
                r0 += 1
            consistent = all(A[r][k] == 0 for r in range(r0, m))
            free_cols = [c for c in range(k) if c not in piv]
            if consistent and not free_cols:
                g = [F(0)] * ne
                for idx, col in enumerate(piv):
                    g[support[col]] = A[idx][k]
                if check(g):
                    return g
    # bounded enumeration over small supports (subset sizes 1..6)
    ne_eff = min(ne, 26)
    for size in range(1, min(6, ne_eff) + 1):
        done = 0
        for combo in itertools.combinations(range(ne_eff), size):
            done += 1
            if done > 4000:
                break
            A = [[rows[j][i] for j in combo] + [tg[i]] for i in active]
            r0 = 0
            piv = []
            m = len(A)
            ok = True
            for col in range(size):
                pr = None
                for r in range(r0, m):
                    if A[r][col] != 0:
                        pr = r
                        break
                if pr is None:
                    ok = False
                    break
                A[r0], A[pr] = A[pr], A[r0]
                inv = F(1) / A[r0][col]
                A[r0] = [v * inv for v in A[r0]]
                for r in range(m):
                    if r != r0 and A[r][col] != 0:
                        fac = A[r][col]
                        A[r] = [a - fac * b for a, b in zip(A[r], A[r0])]
                piv.append(col)
                r0 += 1
            if not ok or r0 < size:
                continue
            if any(A[r][size] != 0 for r in range(r0, m)):
                continue
            g = [F(0)] * ne
            for idx, col in enumerate(piv):
                g[combo[col]] = A[idx][size]
            if check(g):
                return g
    return None


def exact_channel_check(entries, weights, target, t_perp, d):
    """Master exact check on the FULL 16-state channel incl. one-body;
    REJECTS negative weights."""
    if any(w < 0 for w in weights):
        return False, None, None
    U, V, J = target
    sq = []
    lam = F(0)
    for e, w in zip(entries, weights):
        if w == 0:
            continue
        g = -w if e['sign'] == 'comm' else w
        lam -= g * e['sig'][5]
        for v in e['dirs']:
            sq.append((g, v))
    if not hop_compatible(d, t_perp):
        return False, None, None
    Hc = padd(pscale(lift(HOP4), -t_perp), pscale(N_OP, lam))
    for g, v in sq:
        L = lift(v)
        Hc = padd(Hc, pscale(pmul(L, L), g))
    Hp = padd(pscale(lift(HOP4), -t_perp), pscale(D_OP, U))
    Hp = padd(Hp, pscale(M_OP, V))
    for k in range(3):
        Hp = padd(Hp, pscale(SS[k], J[k]))
    return peq(Hc, Hp), lam, sq


def joint_target_matrix(target):
    U, V, J = target
    H = pscale(D_OP, U)
    H = padd(H, pscale(M_OP, V))
    for k in range(3):
        H = padd(H, pscale(SS[k], J[k]))
    return H


_JOINT_CACHE = {}
_JOINT_LP_CACHE = {}


def build_joint_columns(d):
    """Joint full-matrix columns for one class, WITHOUT per-column screening:
    the 16 primitive Pauli single squares O_i^2 (i in BASIS4 order) plus BOTH
    (a+b)^2 and (a-b)^2 for every same-parity basis pair (60 pairs -> 120
    columns).  Columns carrying non-target residual are RETAINED - cancelling
    such residual across columns is exactly what this LP is for (the
    dictionary probe above drops them and stays a single-column diagnostic).
    Signs follow the field convention: comm -> Hamiltonian coefficient -w,
    anticomm -> +w with w >= 0.  Returns (columns, rel, n_pairs)."""
    if d in _JOINT_CACHE:
        return _JOINT_CACHE[d]
    R = R_of(d)
    rel = [kramers_rel(R, M) for M in BASIS4]
    cols = []
    for i in range(16):
        if rel[i] is None:
            continue
        L = lift(BASIS4[i])
        cols.append({'name': 's%d:%s' % (i, BASIS_NAME[i]),
                     'dirs': [BASIS4[i]], 'sign': rel[i], 'mat': pmul(L, L)})
    n_pairs = 0
    for sign_want in ('comm', 'anticomm'):
        idxs = [i for i in range(16) if rel[i] == sign_want]
        for ia, ib in itertools.combinations(idxs, 2):
            n_pairs += 1
            for tag, co in (('+', ((ia, F(1)), (ib, F(1)))),
                            ('-', ((ia, F(1)), (ib, F(-1))))):
                v = None
                for i, c in co:
                    term = pscale(BASIS4[i], c)
                    v = term if v is None else padd(v, term)
                L = lift(v)
                cols.append({'name': 'p%s(%d,%d)' % (tag, ia, ib),
                             'dirs': [v], 'sign': sign_want, 'mat': pmul(L, L)})
    _JOINT_CACHE[d] = (cols, rel, n_pairs)
    return _JOINT_CACHE[d]


def joint_lp_solve(d, target, mix_objective=False):
    """Feasibility of  sum_j s_j w_j O_j^2 + mu N == H_int(U,V,J)  on the FULL
    16-state matrices with w >= 0 and mu free (unconstrained N shift).  A_eq
    is the flattened real/imaginary part of every signed column matrix and of
    the target; all-zero rows are dropped.  No per-column entry-signature
    prescreening is applied.  mix_objective=True minimises
    w(p-(1,2)) - w(p+(1,2)), i.e. drives the solver towards genuine mixed
    Gram usage of the pair (1,2).  Returns (status_class, x, meta)."""
    if d not in _JOINT_LP_CACHE:
        cols, rel, n_pairs = build_joint_columns(d)
        signed, names = [], []
        for c in cols:
            s = F(-1) if c['sign'] == 'comm' else F(1)
            signed.append(pscale(c['mat'], s))
            names.append(c['name'])
        signed.append(N_OP)
        names.append('N')

        def flat(M):
            return ([x for row in M[0] for x in row] +
                    [x for row in M[1] for x in row])

        A_cols = [flat(M) for M in signed]
        keep = [i for i in range(len(A_cols[0]))
                if any(A_cols[k][i] != 0 for k in range(len(A_cols)))]
        A = np.array([[float(A_cols[k][i]) for k in range(len(A_cols))]
                      for i in keep])
        _JOINT_LP_CACHE[d] = (A, keep, names)
    A, keep, names = _JOINT_LP_CACHE[d]
    y = [x for row in joint_target_matrix(target)[0] for x in row] + \
        [x for row in joint_target_matrix(target)[1] for x in row]
    zero_cols = set(range(len(y))) - set(keep)
    if any(y[i] != 0 for i in zero_cols):
        return 'infeasible', None, {'names': names,
                                    'reason': 'target outside the column span'}
    b = np.array([float(y[i]) for i in keep])
    nv = len(names)
    c = np.zeros(nv)
    if mix_objective:
        for k, nm in enumerate(names):
            if nm == 'p+(1,2)':
                c[k] = -1.0
            elif nm == 'p-(1,2)':
                c[k] = 1.0
    bounds = [(0, None)] * (nv - 1) + [(None, None)]
    res = linprog(c, A_eq=A, b_eq=b, bounds=bounds, method='highs')
    if res.status == 0:
        return 'feasible', (res.x if res.x is not None else None), {'names': names}
    if res.status == 2:
        return 'infeasible', None, {'names': names}
    return 'undetermined', None, {'names': names}


def joint_exact_check(cols, weights, mu, target, t_perp, d):
    """Master exact check of a joint witness on the FULL channel (Fraction,
    zero tolerance): -t hop + mu N + sum_j s_j w_j O_j^2 == -t hop + H_int;
    REJECTS negative weights and hop-incompatible classes."""
    if len(cols) != len(weights) or any(w < 0 for w in weights):
        return False, None
    if not hop_compatible(d, t_perp):
        return False, None
    Hc = padd(pscale(lift(HOP4), -t_perp), pscale(N_OP, mu))
    for c, w in zip(cols, weights):
        if w == 0:
            continue
        g = -w if c['sign'] == 'comm' else w
        Hc = padd(Hc, pscale(c['mat'], g))
    Hp = padd(pscale(lift(HOP4), -t_perp), joint_target_matrix(target))
    return peq(Hc, Hp), mu


def path_diagnostics(entries, weights, target, t_perp, d, seed=SEED,
                     samples=64, slices=4, dt=0.125):
    from scipy.linalg import expm
    ok, lam, sq = exact_channel_check(entries, weights, target, t_perp, d)
    if not ok:
        return {'verified': False}
    k0 = p2np(padd(pscale(HOP4, -t_perp), pscale(NF4, lam)))
    fields = []
    for g, v in sq:
        alpha = np.sqrt(complex(-2 * dt * float(g)))
        fields.append((alpha, p2np(v)))          # 4x4 one-particle direction
    rng = np.random.default_rng(seed)
    e1 = expm(-dt * k0)
    max_im = 0.0
    max_res = 0.0
    min_re = float('inf')
    for _ in range(samples):
        prod = np.eye(4, dtype=complex)
        for _ in range(slices):
            prod = prod @ e1
            for alpha, M in fields:
                prod = prod @ expm(alpha * rng.standard_normal() * M)
        w = np.linalg.det(np.eye(4) + prod)
        max_im = max(max_im, abs(w.imag))
        max_res = max(max_res, abs(w - max(0.0, w.real)) / max(1., abs(w)))
        min_re = min(min_re, w.real)
    return {'verified': True, 'max_imag': max_im,
            'max_real_nonneg_residual': max_res, 'min_real': min_re,
            'samples': samples, 'slices': slices, 'dt': dt, 'seed': seed}


# --------------------------------------------------------------------------
# eight-square coverage (exact closed form) and Phi-twirl checks
# --------------------------------------------------------------------------

def spin_delta_boxes(R, j):
    out = []
    for k in range(3):
        relS = kramers_rel(R, pkron(s0(), pscale(SPIN[k], F(1, 2))))
        relD = kramers_rel(R, pkron(sz(), pscale(SPIN[k], F(1, 2))))
        ups, los = [], []
        if relS == 'comm':
            ups.append(-j[k] / 2)
        elif relS == 'anticomm':
            los.append(-j[k] / 2)
        else:
            ups.append(-j[k] / 2); los.append(-j[k] / 2)
        if relD == 'comm':
            ups.append(j[k] / 2)
        elif relD == 'anticomm':
            los.append(j[k] / 2)
        else:
            ups.append(j[k] / 2); los.append(j[k] / 2)
        lo = None
        for x in los:
            lo = x if lo is None else max(lo, x)
        hi = None
        for x in ups:
            hi = x if hi is None else min(hi, x)
        if lo is not None and hi is not None and lo > hi:
            return 'infeasible'
        out.append((lo, hi))
    return out


def eight_square_feasible(d, U, V, j):
    if V > 0:
        return False
    R = R_of(d)
    boxes = spin_delta_boxes(R, j)
    if boxes == 'infeasible':
        return False
    relL = kramers_rel(R, LF4)
    e_hi = -V / 2 if relL == 'anticomm' else F(0)
    slo, shi, unb_lo, unb_hi = F(0), F(0), False, False
    for lo, hi in boxes:
        if lo is None:
            unb_lo = True
        else:
            slo += lo
        if hi is None:
            unb_hi = True
        else:
            shi += hi
    t0, t1 = -2 * U + 2 * V, -2 * U + 2 * V + 8 * e_hi
    t_lo, t_hi = min(t0, t1), max(t0, t1)
    return (unb_hi or slo <= t_hi) and (unb_lo or shi >= t_lo)


PHI = ([[F(1), F(0)], [F(0), F(0)]], [[F(0), F(0)], [F(0), F(1)]])
PHI4 = pkron(PHI, s0())


def phi_conj(M):
    """One-particle image under the documented bilinear homomorphism
    Gamma^dagger B(M) Gamma = B(Phi4 M Phi4^dagger) (docs/uvj-gram.md 2.4)."""
    return pmul(pmul(PHI4, M), pdag(PHI4))


def phi_checks():
    out = {}
    qx, qy = BASIS4[4], BASIS4[8]
    out['phi_Qx_to_Qy'] = peq(phi_conj(qx), qy)
    out['phi_Qy_to_-Qx'] = peq(phi_conj(qy), pscale(qx, F(-1)))
    out['phi_keeps_N'] = peq(phi_conj(NF4), NF4)
    out['phi_keeps_L'] = peq(phi_conj(LF4), LF4)
    sig_mats = [pkron(s0(), pscale(SPIN[k], F(1, 2))) for k in range(3)]
    del_mats = [pkron(sz(), pscale(SPIN[k], F(1, 2))) for k in range(3)]
    out['phi_keeps_Sigma'] = all(peq(phi_conj(m), m) for m in sig_mats)
    out['phi_keeps_Delta'] = all(peq(phi_conj(m), m) for m in del_mats)
    out['phi_hopping_image_is_Qy'] = peq(phi_conj(HOP4), qy)
    perm_ident = True
    for M in BASIS4:
        if kramers_rel(R_of((1, 1, 1)), M) != kramers_rel(R_of((1, 1, 1)),
                                                          phi_conj(M)):
            perm_ident = False
    out['phi_preserves_class0_admissibility'] = perm_ident

    def conj_hphys(U, V, J):
        nn = []
        for k in range(4):
            Ek = zmat(4)
            Ek[k][k] = F(1)
            nn.append(lift(phi_conj(preal(Ek))))
        s1 = [lift(phi_conj(pkron(p1(), pscale(SPIN[k], F(1, 2)))))
              for k in range(3)]
        s2 = [lift(phi_conj(pkron(p2(), pscale(SPIN[k], F(1, 2)))))
              for k in range(3)]
        H = pscale(D_OP, 0) if False else None
        H = padd(pscale(padd(pmul(nn[0], nn[1]), pmul(nn[2], nn[3])), U),
                 pscale(pmul(padd(nn[0], nn[1]), padd(nn[2], nn[3])), V))
        for k in range(3):
            H = padd(H, pscale(pmul(s1[k], s2[k]), J[k]))
        return H

    def h_phys_interaction(U, V, J):
        H = pscale(D_OP, U)
        H = padd(H, pscale(M_OP, V))
        for k in range(3):
            H = padd(H, pscale(SS[k], J[k]))
        return H

    out['phi_keeps_Hint_general'] = peq(conj_hphys(F(1), F(1),
                                                   (F(16, 3), F(4), F(2))),
                                        h_phys_interaction(F(1), F(1),
                                                           (F(16, 3), F(4),
                                                            F(2))))
    return out


# --------------------------------------------------------------------------
# Wu-Zhang Eq. (67) label (docs/uvj-literature.md): class0 same-axis only
# --------------------------------------------------------------------------

def wz_label(U, V, J):
    """'boundary' / 'inside' / 'outside' / 'n/a' per Eq. (67) slacks."""
    if J[0] != J[1] or J[1] != J[2]:
        return 'n/a(anisotropic)'
    s1 = U - (V - J[0] / 4)          # U >= V - J/4
    s2 = (V + 3 * J[0] / 4) - U      # U <= V + 3J/4
    s3 = 3 * J[0] / 4 - (U + 3 * V)  # U + 3V <= 3J/4
    if s1 < 0 or s2 < 0 or s3 < 0:
        return 'outside'
    if s1 == 0 or s2 == 0 or s3 == 0:
        return 'boundary'
    return 'inside'


# --------------------------------------------------------------------------
# targets
# --------------------------------------------------------------------------

PRIORITY = [
    ((F(1), F(1), (F(4),) * 3), 'teeth (criterion-excluded in restricted family)'),
    ((F(1), F(1), (F(16, 3),) * 3), 't8 iso combined (WZ boundary control)'),
    ((F(1), F(-1), (F(-8, 3), F(16, 3), F(16, 3))), 't8 xyz combined'),
    ((F(2), F(2), (F(0),) * 3), 'U>0,V>0,J=0 extreme'),
    ((F(1), F(1), (F(0),) * 3), 'U>0,V>0,J=0'),
    ((F(1), F(2), (F(4),) * 3), 'larger repulsive V'),
    ((F(2), F(1), (F(16, 3),) * 3), 'larger U on the t8 ray'),
    ((F(1), F(1), (F(4), F(4), F(2))), 'anisotropic repulsive'),
]


def main():
    print('== Phi-twirl structural checks (exact) ==')
    phi = phi_checks()
    for k, v in phi.items():
        print(' ', k, '=', v)
    assert phi['phi_Qx_to_Qy'] and phi['phi_Qy_to_-Qx']
    assert phi['phi_keeps_N'] and phi['phi_keeps_L']
    assert phi['phi_keeps_Sigma'] and phi['phi_keeps_Delta']
    assert phi['phi_keeps_Hint_general']
    print('  phi hopping image is Qy (tensor) I: %s '
          '(informational; the kinetic term is not preserved by the twirl)'
          % phi['phi_hopping_image_is_Qy'])

    # Wu-Zhang self-check: (1,1,16/3) must sit on the Eq. (67) boundary
    wz_self = wz_label(F(1), F(1), (F(16, 3),) * 3)
    print('== WZ Eq.(67) self-check ==')
    print(' (1,1,16/3) ->', wz_self)
    assert wz_self == 'boundary', 'WZ boundary self-check failed'

    dictionaries = {}
    for d in CLASSES:
        entries, rel, probe_stats = build_dictionary(d)
        dictionaries[d] = entries
        comm = [BASIS_NAME[i] for i in range(16) if rel[i] == 'comm']
        anti = [BASIS_NAME[i] for i in range(16) if rel[i] == 'anticomm']
        kinds = {}
        for e in entries:
            kinds[e['kind']] = kinds.get(e['kind'], 0) + 1
        print('\n== dictionary %s == comm basis (%d): %s' %
              (CLASS_NAME[d], len(comm), comm))
        print('   anticomm basis (%d): %s' % (len(anti), anti))
        print('   entries: %d  by kind: %s' % (len(entries), kinds))
        for e in entries:
            if e['kind'] == 'probe-mixed':
                continue
            sig = e['sig']
            print('   %-30s %-11s U=%-5s V=%-5s J=%-16s linN=%-5s linL=%s' %
                  (e['name'], e['kind'], sig[0], sig[1],
                   '[%s %s %s]' % sig[2:5], sig[5], sig[6]))
        print('   mixed probe: same-sign pairs=%d, clean crosses=%d, '
              'clean (a+-b)^2 columns=%d  <- genuine mixed Gram columns' %
              (probe_stats['pairs'], probe_stats['cross_clean'],
               probe_stats['columns_clean']))

    print('\n== targets (rows; per-class t_perp: class0=1/2, others=0; '
          'LP is interaction-level, kinetic gates class!=0 at t!=0) ==')
    targets = list(PRIORITY)
    Us = [F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(2)]
    Vs = [F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(2)]
    Jis = [F(0), F(1, 3), F(2, 3), F(1), F(4, 3), F(2), F(3), F(4)]
    for U in Us:
        for V in Vs:
            for J in Jis:
                targets.append(((U, V, (J,) * 3), 'grid'))
    for t in [(F(2), F(-1), (F(2), F(-1), F(-1))),
              (F(1), F(-1), (F(-4), F(4), F(4))),
              (F(1), F(-1), (F(4), F(-4), F(4))),
              (F(1), F(-1), (F(4), F(4), F(-4)))]:
        targets.append((t, 'aniso'))
    unique_targets = {t for t, _ in targets}

    candidates = []
    dict0_status = {}
    counts = {'rows': len(targets), 'unique': len(unique_targets),
              'feasible_cells': 0, 'feasible_rows_set': set(),
              'exact_cells': 0, 'exact_rows_set': set(),
              'undetermined_rows': 0,
              'outside_union_rows': 0, 'outside_union_unique': set(),
              'criterion_agree': 0, 'criterion_total': 0}
    criterion_mismatches = []
    diag_targets = []
    for (U, V, J), tag in targets:
        in8 = [CLASS_NAME[d] for d in CLASSES
               if eight_square_feasible(d, U, V, J)]
        outside = len(in8) == 0
        if outside:
            counts['outside_union_rows'] += 1
            counts['outside_union_unique'].add((U, V, J))
        s = sum(J)
        m = min(J)
        b = max(F(0), V, -m / 4)
        crit = (m >= 4 * V and sorted(J)[0] + sorted(J)[1] >= 0 and
                4 * abs(U) <= s - 4 * V - 8 * b)
        row_cells = {}
        row_undet = False
        for d in CLASSES:
            entries = dictionaries[d]
            status, xf = lp_solve_float(entries, (U, V, J))
            if d == (1, 1, 1):
                dict0_status[(U, V, J)] = status
            cell = {'status': status}
            if status == 'undetermined':
                row_undet = True
            if d == (1, 1, 1) and status != 'undetermined':
                counts['criterion_total'] += 1
                if crit == (status == 'feasible'):
                    counts['criterion_agree'] += 1
                elif len(criterion_mismatches) < 10:
                    criterion_mismatches.append(
                        {'U': str(U), 'V': str(V), 'J': [str(x) for x in J],
                         'criterion': crit, 'dictionary_class0': status})
            if status == 'feasible':
                counts['feasible_cells'] += 1
                counts['feasible_rows_set'].add((U, V, J))
                if outside:
                    need_exact = True
                elif tag != 'grid':
                    need_exact = True
                else:
                    need_exact = False
                if need_exact:
                    g = lp_exact_reconstruct(entries, (U, V, J), xf)
                    if g is not None:
                        ver, lam, _sq = exact_channel_check(
                            entries, g, (U, V, J), T_PERP[d], d)
                        if ver:
                            counts['exact_cells'] += 1
                            counts['exact_rows_set'].add((U, V, J))
                            basis_note = 'class0'
                            if d != (1, 1, 1):
                                dj = tuple(d[k] * J[k] for k in range(3))
                                b8 = eight_square_feasible((1, 1, 1), U, V, dj)
                                bd = lp_solve_float(dictionaries[(1, 1, 1)],
                                                    (U, V, dj))[0] == 'feasible'
                                basis_note = ('basis-change-of-class0'
                                              if (b8 or bd) else
                                              'non-class0-original')
                            mixed_w = {}
                            for e, w in zip(entries, g):
                                if w != 0 and e['kind'] == 'probe-mixed':
                                    mixed_w[e['name']] = w
                            genuine_mixed = False
                            cross_zero_pairs = []
                            for e, w in zip(entries, g):
                                if w != 0 and e['kind'] == 'probe-mixed':
                                    for e2, w2 in zip(entries, g):
                                        if (e2['kind'] == 'probe-mixed' and
                                                e2.get('pair') == e.get('pair')
                                                and e2['name'] != e['name']):
                                            if w != w2:
                                                genuine_mixed = True
                                            else:
                                                cross_zero_pairs.append(
                                                    e['pair'])
                            cand = {'U': str(U), 'V': str(V),
                                    'J': [str(x) for x in J],
                                    'class': CLASS_NAME[d], 'lam': str(lam),
                                    't_perp': str(T_PERP[d]),
                                    'in8': list(in8),
                                    'weights': [str(w) for w in g if w != 0],
                                    'weights_full': [str(w) for w in g],
                                    'entries': [e['name'] for e, w in
                                                zip(entries, g) if w != 0],
                                    'genuine_mixed_usage': genuine_mixed,
                                    'net_cross_zero_pairs':
                                        [str(p) for p in set(cross_zero_pairs)],
                                    'wz': (wz_label(U, V, J) if d == (1, 1, 1)
                                           else 'n/a(non-class0)'),
                                    'basis': basis_note}
                            candidates.append(cand)
                            cell['exact'] = True
            row_cells[CLASS_NAME[d]] = cell
        if row_undet:
            counts['undetermined_rows'] += 1
        interesting = (tag != 'grid' or len(in8) < 4)
        if interesting:
            print(' %-28s U=%-4s V=%-4s J=%-22s in8=%-16s %s' %
                  (tag[:28], U, V, '[%s %s %s]' % tuple(map(str, J)),
                   ','.join(in8) or '-',
                   ' '.join('%s:%s' % (cn, c['status'][:4] +
                                       ('/exact' if c.get('exact') else ''))
                            for cn, c in row_cells.items())))

    print('\n== exact candidates ==')
    for c in candidates:
        print(' ', c)

    print('\n== path diagnostics (complex character) ==')
    diag_rows = []
    for c in candidates:
        if len(diag_rows) >= 3:
            break
        d = [k for k, nm in CLASS_NAME.items() if nm == c['class']][0]
        entries = dictionaries[d]
        weights = [F(w) for w in c['weights_full']]
        tgt = (F(c['U']), F(c['V']), tuple(F(x) for x in c['J']))
        diag = path_diagnostics(entries, weights, tgt, F(c['t_perp']), d=d)
        if diag.get('verified'):
            diag_rows.append((c, diag))
    if diag_rows:
        print(' targets actually diagnosed: %s' %
              '; '.join('(U=%s,V=%s,J=[%s],%s,t=%s)' %
                        (c['U'], c['V'], ','.join(c['J']), c['class'],
                         c['t_perp']) for c, _ in diag_rows))
        print(' seed 17, 64 paths x 4 slices x dt=1/8')
    for c, diag in diag_rows:
        print(' %-22s U=%-4s V=%-4s max|Im w|=%.3e  '
              'real-nonneg res=%.3e  min Re=%.4f' %
              (c['class'], c['U'], c['V'], diag['max_imag'],
               diag['max_real_nonneg_residual'], diag['min_real']))

    print('\n== joint full-matrix LP (class0, t14): no per-column screening ==')
    cols0, rel0, pairs0 = build_joint_columns((1, 1, 1))
    dirty = [c['name'] for c in cols0 if exact_span_coeffs(c['mat']) is None]
    print(' columns: 16 singles + %d same-parity pairs x 2 = %d square '
          'columns + 1 unconstrained N shift' % (pairs0, len(cols0)))
    print(' residual-carrying columns retained (the dictionary probe drops '
          'these: single-column diagnostic, not a joint search): %d'
          % len(dirty))
    reg = (F(1), F(-1), (F(4), F(4), F(4)))
    status, xj, meta = joint_lp_solve((1, 1, 1), reg, mix_objective=True)
    print(' regression (U,V,J)=(1,-1,(4,4,4)): joint LP %s' % status)
    if status == 'feasible' and 'p+(1,2)' in meta['names']:
        names = meta['names']
        ip, im = names.index('p+(1,2)'), names.index('p-(1,2)')
        print('  mix objective max w(p+(1,2)) - w(p-(1,2)) = %.6f'
              % (xj[ip] - xj[im]))
    wmap = {'s12:tauz|sig0': F(3, 8), 's15:tauz|sigz': F(3, 8),
            'p+(1,2)': F(5, 16), 'p+(5,6)': F(1, 16), 'p+(9,10)': F(1, 16),
            'p-(13,14)': F(3, 16)}
    ok_mix, _ = joint_exact_check(
        cols0, [wmap.get(c['name'], F(0)) for c in cols0],
        F(-1, 2), reg, T_PERP[(1, 1, 1)], (1, 1, 1))
    dmap = {'s1:tau0|sigx': F(5, 16), 's2:tau0|sigy': F(5, 16),
            's5:taux|sigx': F(1, 16), 's6:taux|sigy': F(1, 16),
            's9:tauy|sigx': F(1, 16), 's10:tauy|sigy': F(1, 16),
            's12:tauz|sig0': F(3, 8), 's13:tauz|sigx': F(3, 16),
            's14:tauz|sigy': F(3, 16), 's15:tauz|sigz': F(3, 8)}
    ok_diag, _ = joint_exact_check(
        cols0, [dmap.get(c['name'], F(0)) for c in cols0],
        F(-1, 2), reg, T_PERP[(1, 1, 1)], (1, 1, 1))
    print('  exact mixed witness 16(H+N/2) = 6O12^2 - 6O15^2 + 5(O1+O2)^2 + '
          '(O5+O6)^2 + (O9+O10)^2 - 3(O13-O14)^2, mu = -1/2: verified=%s'
          % ok_mix)
    print('  exact diagonal alternative (including paired squares, same target): '
          'verified=%s' % ok_diag)

    def xop(ia, ib):
        La, Lb = lift(BASIS4[ia]), lift(BASIS4[ib])
        return padd(pmul(La, Lb), pmul(Lb, La))

    zero16 = (zmat(16), zmat(16))
    cross_nonzero = all(not peq(xop(ia, ib), zero16)
                        for ia, ib in ((1, 2), (5, 6), (9, 10), (13, 14)))
    cross_sum = padd(padd(pscale(xop(1, 2), F(5)), pscale(xop(5, 6), F(1))),
                     padd(pscale(xop(9, 10), F(1)),
                          pscale(xop(13, 14), F(3))))
    print('  pair cross operators all nonzero: %s; weighted cross sum '
          '(5,1,1,3) = 0: %s -> alternative representation of an '
          'already-covered target, NOT a region extension'
          % (cross_nonzero, peq(cross_sum, zero16)))
    for tgt, expect, note in [((F(1), F(1), (F(4),) * 3), 'infeasible', 'teeth'),
                              ((F(1), F(1), (F(16, 3),) * 3), 'feasible',
                               'WZ boundary control')]:
        st, _, _ = joint_lp_solve((1, 1, 1), tgt)
        print('  control (U,V,J)=(%s,%s,[%s]) joint LP %-11s expected %s (%s)'
              % (tgt[0], tgt[1], ','.join(map(str, tgt[2])), st, expect, note))
    joint_only = []
    agree = diag_only = undet = 0
    for tgt in sorted(unique_targets):
        st0 = dict0_status.get(tgt)
        stj, _, _ = joint_lp_solve((1, 1, 1), tgt)
        if stj == 'undetermined' or st0 == 'undetermined':
            undet += 1
        elif stj == 'feasible' and st0 != 'feasible':
            joint_only.append(tgt)
        elif stj == st0:
            agree += 1
        else:
            diag_only += 1
    print(' full-table class0 comparison (joint vs diagonal dictionary): '
          'agree=%d  joint-only=%d  diagonal-only=%d  undetermined=%d'
          % (agree, len(joint_only), diag_only, undet))
    for tgt in joint_only[:10]:
        st, xj, meta = joint_lp_solve((1, 1, 1), tgt)
        verified = False
        if st == 'feasible' and xj is not None:
            for den in (8, 16, 48, 96, 240):
                w = []
                good = True
                for v in xj[:-1]:
                    scaled = float(v) * den
                    num = int(round(scaled))
                    if abs(scaled - num) > 1e-6 * max(1., abs(scaled)):
                        good = False
                        break
                    w.append(F(num, den))
                if good:
                    mu = F(xj[-1]).limit_denominator(1000000)
                    verified, _ = joint_exact_check(
                        cols0, w, mu, tgt, T_PERP[(1, 1, 1)], (1, 1, 1))
                    if verified:
                        break
        print('  joint-only row (U,V,J)=(%s,%s,[%s]): float feasible, exact '
              'verification %s%s' %
              (tgt[0], tgt[1], ','.join(map(str, tgt[2])), verified,
               '' if verified else ' (candidate NOT exact-verified)'))
    if not joint_only:
        print(' no joint-only rows: on this target list the joint LP does not '
              'enlarge the class0 dictionary feasible set (numerical '
              'observation, not a general proof)')

    print('\n== summary ==')
    print(' rows: %d  unique targets: %d' %
          (counts['rows'], counts['unique']))
    feas_rows = sum(1 for t, _ in targets if t in counts['feasible_rows_set'])
    exact_rows = sum(1 for t, _ in targets if t in counts['exact_rows_set'])
    print(' feasible (row x class) cells (float): %d  feasible rows (any '
          'class): %d  unique feasible targets: %d' %
          (counts['feasible_cells'], feas_rows,
           len(counts['feasible_rows_set'])))
    print(' exact (row x class) cells: %d  exact rows (any class): %d  '
          'unique exact targets: %d' %
          (counts['exact_cells'], exact_rows,
           len(counts['exact_rows_set'])))
    covered = [c for c in candidates if c['in8']]
    wz_known = [c for c in candidates if not c['in8'] and
                c['wz'] in ('boundary', 'inside')]
    wz_out = [c for c in candidates if not c['in8'] and c['wz'] == 'outside']
    unlabelled = [c for c in candidates if not c['in8'] and
                  c['wz'].startswith('n/a')]
    print(' exact cells: %d = %d eight-square-union covered + %d WZ(67) '
          'inside/boundary + %d WZ outside + %d unlabelled (anisotropic)'
          % (len(candidates), len(covered), len(wz_known), len(wz_out),
             len(unlabelled)))
    print(' per-class t_perp: class0=1/2, class1-3=0; LP results are '
          'interaction-level, kinetic compatibility gates class!=0 at t!=0')
    print(' rows outside eight-square union: %d  unique outside union: %d' %
          (counts['outside_union_rows'], len(counts['outside_union_unique'])))
    print(' criterion (class0 projection) vs dictionary: %d/%d agree' %
          (counts['criterion_agree'], counts['criterion_total']))
    for mm in criterion_mismatches:
        print(' mismatch:', mm)
    print(' mixed usage among single-column-screened witnesses only: %s' %
          any(c['genuine_mixed_usage'] for c in candidates))
    print(' NOTE: positive hits are candidates only (no Lean acceptance);')
    print(' numerical non-solutions are not exclusion proofs; grid agreement')
    print(' is not a general proof.')


if __name__ == '__main__':
    main()
