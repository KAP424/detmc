"""Exact exploration v2: relations among the 16 squares + basis + no-shift."""
import sys, os
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.uvj_psd import (TARGETS, PLUS0, MINUS0, pair_op, ip, mat_vec,
                                 D_SIGNS)
from experiments.uvj_gram import D_OP, M_OP, SS

N = 16


def zop():
    return ([[F(0)] * N for _ in range(N)], [[F(0)] * N for _ in range(N)])


def addop(A, B):
    return ([[A[0][i][j] + B[0][i][j] for j in range(N)] for i in range(N)],
            [[A[1][i][j] + B[1][i][j] for j in range(N)] for i in range(N)])


def scaleop(A, s):
    return ([[A[0][i][j] * s for j in range(N)] for i in range(N)],
            [[A[1][i][j] * s for j in range(N)] for i in range(N)])


def subop(A, B):
    return addop(A, scaleop(B, F(-1)))


def eqop(A, B):
    return all(A[0][i][j] == B[0][i][j] and A[1][i][j] == B[1][i][j]
               for i in range(N) for j in range(N))


def lincomb(coeffs, ops):
    out = zop()
    for c, O in zip(coeffs, ops):
        out = addop(out, scaleop(O, c))
    return out


diagPL = [pair_op(j, j, -1) for j in PLUS0]
diagML = [pair_op(j, j, +1) for j in MINUS0]
squares = diagPL + diagML  # index 0..5 plus, 6..15 minus
tgt = TARGETS

# ---- 1. identities (corrected) --------------------------------------------
def coeff_vec(pairs):
    v = [F(0)] * 16
    for idx, c in pairs:
        v[idx] = c
    return v

idents = {
    "N":   (coeff_vec([(0, F(-1, 4)), (3, F(-1, 4)), (6, F(1, 4)), (15, F(1, 4))]), tgt[0]),
    "D":   (coeff_vec([(0, F(-1, 8)), (3, F(1, 8)), (6, F(-1, 8)), (15, F(1, 8))]), tgt[1]),
    "M":   (coeff_vec([(0, F(-1, 4)), (15, F(-1, 4))]), tgt[2]),
    "SSx": (coeff_vec([(3, F(1, 16)), (6, F(1, 16))]), tgt[3]),
    "SSy": (coeff_vec([(4, F(1, 16)), (7, F(1, 16))]), tgt[4]),
    "SSz": (coeff_vec([(5, F(1, 16)), (8, F(1, 16))]), tgt[5]),
}
print("== target-in-squares identities ==")
for name, (coeffs, target) in idents.items():
    print(f"  {name}: {eqop(lincomb(coeffs, squares), target)}")

# ---- 2. square Gram, rank, null space -------------------------------------
T1 = [[ip(squares[a], squares[b]) for b in range(16)] for a in range(16)]


def rref_int(M):
    """In-place Gaussian elimination (reduced) over Fractions.
    Returns (matrix, pivot_cols)."""
    M = [list(r) for r in M]
    ncol = len(M[0])
    piv = []
    r = 0
    for c in range(ncol):
        p = None
        for rr in range(r, len(M)):
            if M[rr][c] != 0:
                p = rr
                break
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        q = M[r][c]
        M[r] = [x / q for x in M[r]]
        for rr in range(len(M)):
            if rr != r and M[rr][c] != 0:
                f = M[rr][c]
                M[rr] = [a - f * b for a, b in zip(M[rr], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M, piv


R, piv = rref_int(T1)
print("== square Gram T1 ==")
print("  rank:", len(piv), "pivot cols:", piv)
# null space of T1 (relations among squares)
free = [c for c in range(16) if c not in piv]
rels = []
for f_ in free:
    v = [F(0)] * 16
    v[f_] = F(1)
    for r_ in range(len(piv)):
        v[piv[r_]] = -R[r_][f_]
    rels.append(v)
print("  #relations:", len(rels))
for k, v in enumerate(rels):
    terms = [(i, str(c)) for i, c in enumerate(v) if c != 0]
    print(f"   rel{k}:", terms)

# basis = pivot columns; verify T1[B][B] invertible and relations are real
B = piv
TB = [[T1[a][b] for b in B] for a in B]
TBinv = mat_inv_local(TB) if False else None


def mat_inv(A):
    n = len(A)
    W = [list(row) + [F(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = next((r for r in range(c, n) if W[r][c] != 0), None)
        if p is None:
            raise ValueError("singular")
        W[c], W[p] = W[p], W[c]
        q = W[c][c]
        W[c] = [x / q for x in W[c]]
        for r in range(n):
            if r != c and W[r][c] != 0:
                f_ = W[r][c]
                W[r] = [W[r][k] - f_ * W[c][k] for k in range(2 * n)]
    return [row[n:] for row in W]


TBinv = mat_inv(TB)
prod = [[sum(TB[i][k] * TBinv[k][j] for k in range(len(B))) for j in range(len(B))]
        for i in range(len(B))]
print("  basis Gram invertible:",
      all(prod[i][j] == (1 if i == j else 0) for i in range(len(B)) for j in range(len(B))))
# relations actually kill the squares?
for k, v in enumerate(rels):
    op = lincomb(v, squares)
    print(f"   rel{k} kills square combo: {eqop(op, zop())}")

# express each non-basis square via basis (from the relations)
# for each relation: sum_i v_i Sq_i = 0 -> solve for one non-basis square
print("== basis indices (squares order) ==", B)
print("   plus indices 0-5, minus 6-15; labels plus:", [label_name_safe(j) for j in PLUS0] if False else PLUS0)


def label_name_safe(j):
    from experiments.uvj_psd import label_name
    return label_name(j)


# ---- 3. no-shift linear feasibility ---------------------------------------
def channel_gen(sector, ia, ib):
    sign = -1 if sector == "p" else 1
    j = PLUS0[ia] if sector == "p" else MINUS0[ia]
    k = PLUS0[ib] if sector == "p" else MINUS0[ib]
    return pair_op(j, k, sign)


def vec(op):
    out = []
    for i in range(N):
        for j in range(N):
            out.append(op[0][i][j])
            out.append(op[1][i][j])
    return out


gens = []
for s in ("p", "m"):
    n = 6 if s == "p" else 10
    for ia in range(n):
        for ib in range(n):
            gens.append(channel_gen(s, ia, ib))

cols = [vec(g) for g in gens]


def in_span(cols, y):
    A = [list(c) + [F(0)] for c in cols]
    A.append(list(y) + [F(1)])
    M, pv = rref_int(A)
    last = M[-1]
    for c in pv:
        if c < len(y) and last[c] != 0:
            return True, None
    if last[len(y)] != 0:
        w = last[:len(y)]
        return False, w
    return True, None


def h_int(U, V, J):
    H = addop(scaleop(D_OP, U), scaleop(M_OP, V))
    for k in range(3):
        H = addop(H, scaleop(SS[k], J[k]))
    return H


points = [
    (F(1), F(1), (F(6), F(6), F(6))),
    (F(1), F(-1), (F(6), F(6), F(6))),
    (F(1), F(-1), (F(-8, 3), F(16, 3), F(16, 3))),
    (F(0), F(-1), (F(2), F(2), F(2))),
    (F(-1), F(0), (F(4), F(4), F(4))),
    (F(1, 2), F(-2, 3), (F(1), F(5, 2), F(3))),
]
print("== no-shift linear feasibility ==")
for (U, V, J) in points:
    target = h_int(U, V, J)
    ok, w = in_span(cols, vec(target))
    print(f"  (U,V,J)=({U},{V},{tuple(str(x) for x in J)}): in span: {ok}")
