"""Exact exploration for the class-0 PSD Gram lower bound (task t1).

1. Verify the six target-in-squares identities against the Lean literal tables.
2. Compute the 16x16 square Gram T1 (diagPL/diagML with signs absorbed) and its
   exact inverse; report invertibility.
3. Test the *no-shift* linear feasibility: does there exist ANY (not necessarily
   PSD) real Gp (6x6), Gm (10x10) with Hchan Gp Gm = interactionModel U V J
   (no lambda*N term)?  If not, extract the separating functional W.
"""
import sys, os, json
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.uvj_psd import (TARGETS, PLUS0, MINUS0, label_name, pair_op,
                                 ip, mat_inv, mat_vec, D_SIGNS)
from experiments.uvj_gram import BASIS4, D_OP, M_OP, N_OP, SS, lift, padd, pmul, pscale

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


# square operators with Lean sign convention: diagPL i = -Q+ i^2, diagML j = +Q- j^2
diagPL = [pair_op(j, j, -1) for j in PLUS0]
diagML = [pair_op(j, j, +1) for j in MINUS0]

# ---- 1. target-in-squares identities -------------------------------------
tgt = TARGETS  # [N, D, M, SSx, SSy, SSz]
squares = diagPL + diagML

idents = {
    "N":  ([F(-1, 4), F(0, 1), F(0, 1), F(-1, 4), F(0, 1), F(0, 1),
            F(1, 4), F(0, 1), F(0, 1), F(0, 1), F(0, 1), F(0, 1),
            F(0, 1), F(0, 1), F(0, 1), F(1, 4)], tgt[0]),
    "D":  ([F(-1, 8), F(0, 1), F(0, 1), F(1, 8), F(0, 1), F(0, 1),
            F(-1, 8), F(0, 1), F(0, 1), F(0, 1), F(0, 1), F(0, 1),
            F(0, 1), F(0, 1), F(0, 1), F(1, 8)], tgt[1]),
    "M":  ([F(-1, 4), F(0, 1), F(0, 1), F(0, 1), F(0, 1), F(0, 1),
            F(0, 1), F(0, 1), F(0, 1), F(0, 1), F(0, 1), F(0, 1),
            F(0, 1), F(0, 1), F(0, 1), F(-1, 4)], tgt[2]),
    "SSx": ([F(0, 1), F(0, 1), F(0, 1), F(1, 16), F(0, 1), F(0, 1),
             F(1, 16), F(0, 1), F(0, 1), F(0, 1), F(0, 1), F(0, 1),
             F(0, 1), F(0, 1), F(0, 1), F(0, 1)], tgt[3]),
    "SSy": ([F(0, 1), F(0, 1), F(0, 1), F(0, 1), F(1, 16), F(0, 1),
             F(0, 1), F(0, 1), F(1, 16), F(0, 1), F(0, 1), F(0, 1),
             F(0, 1), F(1, 16), F(0, 1), F(0, 1)], tgt[4]),
    "SSz": ([F(0, 1), F(0, 1), F(0, 1), F(0, 1), F(0, 1), F(1, 16),
             F(0, 1), F(0, 1), F(0, 1), F(0, 1), F(1, 16), F(0, 1),
             F(0, 1), F(0, 1), F(1, 16), F(0, 1)], tgt[5]),
}

print("== target-in-squares identities ==")
for name, (coeffs, target) in idents.items():
    ok = eqop(lincomb(coeffs, squares), target)
    print(f"  {name}: {ok}")

# ---- 2. square Gram T1 and inverse ----------------------------------------
T1 = [[ip(squares[a], squares[b]) for b in range(16)] for a in range(16)]
T1inv = mat_inv(T1)
prod = [[sum(T1[i][k] * T1inv[k][j] for k in range(16)) for j in range(16)]
        for i in range(16)]
ok_inv = all(prod[i][j] == (1 if i == j else 0) for i in range(16) for j in range(16))
print("== square Gram 16x16 ==")
print("  invertible (exact inverse verified):", ok_inv)
print("  T1 row0:", [str(x) for x in T1[0]])

# ---- 3. no-shift linear feasibility ---------------------------------------
def channel_gen(sector, ia, ib):
    """Operator contribution of one Gram entry: pair_op with the sector sign."""
    sign = -1 if sector == "p" else 1
    j = PLUS0[ia] if sector == "p" else MINUS0[ia]
    k = PLUS0[ib] if sector == "p" else MINUS0[ib]
    return pair_op(j, k, sign)


def vec(op):
    """Real vectorization (512 entries)."""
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
print("== no-shift linear feasibility ==")
print("  generators:", len(gens))

cols = [vec(g) for g in gens]


def rref(rows):
    """Gaussian elimination over Fractions; rows is a list of lists."""
    M = [list(r) for r in rows]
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


def in_span(cols, y):
    """Is y in the span of cols?  Returns (bool, certificate_row or None).
    certificate: a vector w with w.cols = 0 for all cols and w.y != 0."""
    A = [list(c) + [F(0)] for c in cols]
    A.append(list(y) + [F(1)])
    M, piv = rref(A)
    last = M[-1]
    # if the last row has pivots only in the y-column, y is outside the span
    for c in piv:
        if c < len(y) and last[c] != 0:
            return True, None
    if last[len(y)] != 0:
        w = last[:len(y)]
        # verify
        assert all(sum(w[k] * c[k] for k in range(len(y))) == 0 for c in cols)
        assert sum(w[k] * y[k] for k in range(len(y))) != 0
        return False, w
    return True, None


def h_int(U, V, J):
    H = addop(scaleop(D_OP, U), scaleop(M_OP, V))
    for k in range(3):
        H = addop(H, scaleop(SS[k], J[k]))
    return H


points = [
    (F(1), F(1), (F(6), F(6), F(6))),          # RayCond, V>0 case
    (F(1), F(-1), (F(6), F(6), F(6))),         # test point
    (F(1), F(-1), (F(-8, 3), F(16, 3), F(16, 3))),  # rayJex
    (F(0), F(-1), (F(2), F(2), F(2))),
    (F(-1), F(0), (F(4), F(4), F(4))),
    (F(1, 2), F(-2, 3), (F(1), F(5, 2), F(3))),
]
for (U, V, J) in points:
    target = h_int(U, V, J)
    ok, w = in_span(cols, vec(target))
    print(f"  (U,V,J)=({U},{V},{J}): target in linear span of channel gens: {ok}")
    if not ok:
        print("    -> no-shift fails LINEARLY (strict counterexample point)")
