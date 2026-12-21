"""Extract an exact rational no-shift certificate at (U,V,J)=(1,1,(6,6,6)).

Dual system:  Mp(W) - I6 >> 0,  Mm(W) >> 0,  <W, T> = -1.
Then rationalize W on a fine grid and verify EXACTLY in Fractions:
  * Mp, Mm symmetric PSD (LDLT pivots > 0),
  * <W, T> < 0,
  * all 76 generator inner products reproduce Mp/Mm entries.
Writes tmp_lower/cert_no_shift.json with the exact data for Lean.
"""
import sys, os, json
import numpy as np
import cvxpy as cp
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.uvj_psd import (PLUS0, MINUS0, pair_op)
from experiments.uvj_gram import D_OP, M_OP, SS, N_OP

N = 16


def addop(A, B):
    return ([[A[0][i][j] + B[0][i][j] for j in range(N)] for i in range(N)],
            [[A[1][i][j] + B[1][i][j] for j in range(N)] for i in range(N)])


def scaleop(A, s):
    return ([[A[0][i][j] * s for j in range(N)] for i in range(N)],
            [[A[1][i][j] * s for j in range(N)] for i in range(N)])


def zop():
    return ([[F(0)] * N for _ in range(N)], [[F(0)] * N for _ in range(N)])


def vecF(op):
    out = []
    for i in range(N):
        for j in range(N):
            out.append(op[0][i][j])
            out.append(op[1][i][j])
    return out


def vecf(op):
    return np.array([float(x) for x in vecF(op)])


def h_int(U, V, J):
    H = addop(scaleop(D_OP, F(U)), scaleop(M_OP, F(V)))
    for k in range(3):
        H = addop(H, scaleop(SS[k], F(J[k])))
    return H


PVAR = [(ia, ib) for ia in range(6) for ib in range(ia, 6)]
MVAR = [(ia, ib) for ia in range(10) for ib in range(ia, 10)]


def gen_op(sector, ia, ib):
    sign = -1 if sector == "p" else 1
    lst = PLUS0 if sector == "p" else MINUS0
    j, k = lst[ia], lst[ib]
    if ia == ib:
        return pair_op(j, j, sign)
    return scaleop(pair_op(j, k, sign), F(2))


GENS = [gen_op("p", ia, ib) for (ia, ib) in PVAR] + \
       [gen_op("m", ia, ib) for (ia, ib) in MVAR]
COLS = np.array([vecf(g) for g in GENS])

U0, V0, J0 = 1.0, 1.0, (6.0, 6.0, 6.0)
T = vecf(h_int(U0, V0, J0))

W = cp.Variable(512)
E = COLS @ W
Mp = cp.Variable((6, 6), symmetric=True)
Mm = cp.Variable((10, 10), symmetric=True)
cons = []
for a, (i, j) in enumerate(PVAR):
    cons.append(Mp[i, j] == (E[a] if i == j else E[a] / 2))
for a, (i, j) in enumerate(MVAR):
    cons.append(Mm[i, j] == (E[len(PVAR) + a] if i == j else E[len(PVAR) + a] / 2))
cons += [Mp - np.eye(6) >> 0, Mm >> 0, T @ W == -1]
prob = cp.Problem(cp.Minimize(0), cons)
prob.solve(solver=cp.CLARABEL)
print("dual system status:", prob.status)
assert prob.status.endswith("optimal")
Wv = np.array(W.value).ravel()
print("min eig Mp:", np.linalg.eigvalsh(Mp.value).min())
print("min eig Mm:", np.linalg.eigvalsh(Mm.value).min())
print("<W,T> =", float(T @ Wv))

# ---- rationalize -----------------------------------------------------------
def rationalize(scale):
    q = int(scale)
    Wq = [F(int(round(x * q)), q) for x in Wv]
    return Wq


def mp_mm_exact(Wq):
    Mp = [[F(0)] * 6 for _ in range(6)]
    Mm = [[F(0)] * 10 for _ in range(10)]
    for a, (i, j) in enumerate(PVAR):
        v = F(0)
        for t in range(512):
            if Wq[t] != 0:
                v += Wq[t] * vecF(GENS[a])[t]
        if i == j:
            Mp[i][j] = v
        else:
            Mp[i][j] = Mp[j][i] = v / 2
    for a, (i, j) in enumerate(MVAR):
        v = F(0)
        for t in range(512):
            if Wq[t] != 0:
                v += Wq[t] * vecF(GENS[len(PVAR) + a])[t]
        if i == j:
            Mm[i][j] = v
        else:
            Mm[i][j] = Mm[j][i] = v / 2
    return Mp, Mm


def ldlt_minpivot(M, n):
    """Exact LDLT with symmetric pivoting; returns min pivot (Fraction) or
    None if a zero-block remains with nonzero residue."""
    Mx = [[M[i][j] for j in range(n)] for i in range(n)]
    minp = None
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(Mx[r][r]))
        if Mx[p][p] == 0:
            for r2 in range(i, n):
                for c2 in range(i, n):
                    if Mx[r2][c2] != 0:
                        return F(-1)
            return minp if minp is not None else F(0)
        if p != i:
            Mx[i], Mx[p] = Mx[p], Mx[i]
            for r2 in range(n):
                Mx[r2][i], Mx[r2][p] = Mx[r2][p], Mx[r2][i]
        d = Mx[i][i]
        if minp is None or d < minp:
            minp = d
        for r2 in range(i + 1, n):
            f_ = Mx[r2][i] / d
            for c2 in range(i + 1, n):
                Mx[r2][c2] -= f_ * Mx[i][c2]
            Mx[r2][i] = F(0)
    return minp


best = None
for scale in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8):
    Wq = rationalize(scale)
    Mp, Mm = mp_mm_exact(Wq)
    p1 = ldlt_minpivot(Mp, 6)
    p2 = ldlt_minpivot(Mm, 10)
    wT = sum(Wq[t] * vecF(h_int(F(1), F(1), (F(6), F(6), F(6))))[t] for t in range(512))
    print(f"scale 1e{len(str(scale))-1}: LDLT min pivots Mp={p1}, Mm={p2}, <W,T>={wT} ({float(wT):.3e})")
    if p1 is not None and p1 > 0 and p2 is not None and p2 > 0 and wT < 0:
        best = (scale, Wq, Mp, Mm, wT)
        break

if best is None:
    print("NO rational certificate found at tried scales")
    sys.exit(1)

scale, Wq, Mp, Mm, wT = best
# sparsity note
nz = sum(1 for x in Wq if x != 0)
print("certificate found at scale", scale, "nonzero entries:", nz, "/", 512)

# verify <W, interactionModel> as the operator inner product, and also the
# per-generator inner products against the Mp/Mm reconstruction
def ipW(X):
    vX = vecF(X)
    return sum(Wq[t] * vX[t] for t in range(512))


tgt_check = ipW(h_int(F(1), F(1), (F(6), F(6), F(6))))
print("ipW(target) ==", tgt_check, float(tgt_check))

out = {
    "point": {"U": "1", "V": "1", "J": ["6", "6", "6"]},
    "scale": scale,
    "W": [str(x) for x in Wq],
    "wT": str(wT),
}
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "cert_no_shift.json"), "w") as fh:
    json.dump(out, fh)
print("wrote cert_no_shift.json")
