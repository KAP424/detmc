"""Explore v6b: dual-SDP certificate search for the no-shift problem."""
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

# dual formulation: variables W (512); e_k = <COLS_k, W>
W = cp.Variable(512)
E = COLS @ W          # length-76: <gen_k, W>
Ep = E[:len(PVAR)]
Em = E[len(PVAR):]
Mp = cp.Variable((6, 6), symmetric=True)
Mm = cp.Variable((10, 10), symmetric=True)
cons = []
for i in range(6):
    for j in range(i, 6):
        a = [k for k, (ia, ib) in enumerate(PVAR) if (ia, ib) == (i, j)][0]
        if i == j:
            cons.append(Mp[i, j] == Ep[a])
        else:
            cons.append(Mp[i, j] == Ep[a] / 2)
for i in range(10):
    for j in range(i, 10):
        a = [k for k, (ia, ib) in enumerate(MVAR) if (ia, ib) == (i, j)][0]
        if i == j:
            cons.append(Mm[i, j] == Em[a])
        else:
            cons.append(Mm[i, j] == Em[a] / 2)
cons += [Mp - np.eye(6) >> 0, Mm >> 0]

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
]
for (U, V, J) in points:
    T = vecf(h_int(U, V, J))
    prob = cp.Problem(cp.Minimize(T @ W), cons)
    prob.solve(solver=cp.CLARABEL)
    val = prob.value if prob.value is not None else float('nan')
    print(f"(U,V,J)=({U},{V},{J}): dual min <W,T> = {val:.6f}  [{prob.status}]")
    if val < -1e-7:
        Wv = np.array(W.value).ravel()
        print("   certificate W (min eig Mp, Mm):",
              np.linalg.eigvalsh(Mp.value).min(),
              np.linalg.eigvalsh(Mm.value).min())
