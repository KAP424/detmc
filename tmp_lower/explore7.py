"""Explore v7: extract no-shift separating rays and sweep the RayCond region."""
import sys, os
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


def vecf(op):
    out = []
    for i in range(N):
        for j in range(N):
            out.append(float(op[0][i][j]))
            out.append(float(op[1][i][j]))
    return np.array(out)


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


GEN = ([("p", ia, ib) for (ia, ib) in PVAR] +
       [("m", ia, ib) for (ia, ib) in MVAR])
COLS = np.array([vecf(gen_op(*g)) for g in GEN])
yN = vecf(N_OP)

# Build the Mp/Mm linear maps as explicit matrices acting on W (512):
# Mp_{ij} = c_k . W  with c_k = COLS[k] (k the variable index), /2 off-diag
AMAP = np.zeros((76, 512))
for k in range(76):
    AMAP[k] = COLS[k]

points = [
    (1.0, 1.0, (6.0, 6.0, 6.0)),
    (1.0, -1.0, (6.0, 6.0, 6.0)),
    (1.0, -1.0, (-8 / 3, 16 / 3, 16 / 3)),
    (0.0, -1.0, (2.0, 2.0, 2.0)),
    (-1.0, 0.0, (4.0, 4.0, 4.0)),
    (0.5, -2 / 3, (1.0, 2.5, 3.0)),
    (1.0, -1.0, (4.0, 8.0, 8.0)),
    (2.0, 1.0, (8.0, 8.0, 8.0)),
    (-1.0, -1.0, (2.0, 6.0, 6.0)),
    (0.0, 0.0, (4.0, 4.0, 4.0)),
]


def sweep(U, V, J):
    T = vecf(h_int(U, V, J))
    W = cp.Variable(512)
    E = COLS @ W
    Mp = cp.Variable((6, 6), symmetric=True)
    Mm = cp.Variable((10, 10), symmetric=True)
    cons = []
    for i in range(6):
        for j in range(i, 6):
            a = [k for k, (ia, ib) in enumerate(PVAR) if (ia, ib) == (i, j)][0]
            cons.append(Mp[i, j] == (Ep_eval := E[a]) if i == j else Mp[i, j] == E[a] / 2)
    for i in range(10):
        for j in range(i, 10):
            a = len(PVAR) + [k for k, (ia, ib) in enumerate(MVAR) if (ia, ib) == (i, j)][0]
            cons.append(Mm[i, j] == (E[a] if i == j else E[a] / 2))
    cons += [Mp - np.eye(6) >> 0, Mm >> 0]
    # (1) primal-style feasibility via bounded dual: T@W == -1
    prob = cp.Problem(cp.Minimize(0), cons + [T @ W == -1])
    prob.solve(solver=cp.CLARABEL)
    if prob.status.endswith("optimal"):
        Wv = np.array(W.value).ravel()
        MpW = Mp.value
        MmW = Mm.value
        evp = np.linalg.eigvalsh(MpW).min()
        evm = np.linalg.eigvalsh(MmW).min()
        return ("INFEASIBLE", Wv, evp, evm)
    return (f"feasible-or-unknown[{prob.status}]", None, None, None)


for (U, V, J) in points:
    st, Wv, evp, evm = sweep(U, V, J)
    line = f"(U,V,J)=({U},{V},{J}): {st}"
    if Wv is not None:
        line += f"  (min eig Mp={evp:.2e}, Mm={evm:.2e})"
    print(line)
