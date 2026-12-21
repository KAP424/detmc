"""Explore v6: SDP feasibility of the NO-SHIFT problem (exact input data).

Primal:  exists Gp PSD(6), Gm PSD(10) with Hchan(Gp,Gm) = interactionModel U V J.
If infeasible: extract the dual functional W and verify dual feasibility
numerically; then rationalize to an exact certificate.
Also: over the SHIFTED-feasible set (Hchan + lam*N = target), report the
achievable lam interval (min/max) to see whether lam = 0 is reachable.
"""
import sys, os
import numpy as np
import cvxpy as cp
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.uvj_psd import (PLUS0, MINUS0, pair_op)
from experiments.uvj_gram import D_OP, M_OP, SS, N_OP

N = 16


def zop():
    return ([[F(0)] * N for _ in range(N)], [[F(0)] * N for _ in range(N)])


def addop(A, B):
    return ([[A[0][i][j] + B[0][i][j] for j in range(N)] for i in range(N)],
            [[A[1][i][j] + B[1][i][j] for j in range(N)] for i in range(N)])


def scaleop(A, s):
    return ([[A[0][i][j] * s for j in range(N)] for i in range(N)],
            [[A[1][i][j] * s for j in range(N)] for i in range(N)])


def vecf(op):
    """float vectorization (512)"""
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
COLS = np.array([vecf(gen_op(*g)) for g in GEN])  # 76 x 512

# dual matrices M^p(W): 6x6, M^m(W): 10x10, entries from W
def Mp(W):
    M = np.zeros((6, 6))
    for a, (ia, ib) in enumerate(PVAR):
        v = float(np.dot(W, COLS[a]))
        if ia == ib:
            M[ia][ib] = v
        else:
            M[ia][ib] = M[ib][ia] = v / 2
    return M


def Mm(W):
    M = np.zeros((10, 10))
    for a, (ia, ib) in enumerate(MVAR):
        v = float(np.dot(W, COLS[len(PVAR) + a]))
        if ia == ib:
            M[ia][ib] = v
        else:
            M[ia][ib] = M[ib][ia] = v / 2
    return M


def vecN():
    return vecf(N_OP)


yN = vecN()

points = [
    (1.0, 1.0, (6.0, 6.0, 6.0)),
    (1.0, -1.0, (6.0, 6.0, 6.0)),
    (1.0, -1.0, (-8 / 3, 16 / 3, 16 / 3)),
    (0.0, -1.0, (2.0, 2.0, 2.0)),
    (-1.0, 0.0, (4.0, 4.0, 4.0)),
    (0.5, -2 / 3, (1.0, 2.5, 3.0)),
    (1.0, -1.0, (4.0, 8.0, 8.0)),
    (2.0, 1.0, (8.0, 8.0, 8.0)),
]

for (U, V, J) in points:
    T = vecf(h_int(U, V, J))
    # ---- no-shift feasibility ----
    Gp = cp.Variable((6, 6), symmetric=True)
    Gm = cp.Variable((10, 10), symmetric=True)
    x = cp.hstack([cp.vec(Gp, order='C'), cp.vec(Gm, order='C')])  # not used
    # Build L(G) via explicit coefficient vector on upper-triangular entries
    idx_p = [ (i, j) for i in range(6) for j in range(i, 6) ]
    idx_m = [ (i, j) for i in range(10) for j in range(i, 10) ]
    coef_p = [Gp[i, j] for (i, j) in idx_p]
    coef_m = [Gm[i, j] for (i, j) in idx_m]
    coefs = coef_p + coef_m
    Lexpr = sum(coefs[k] * COLS[k] for k in range(len(GEN)))
    prob = cp.Problem(cp.Minimize(0), [Lexpr == T, Gp >> 0, Gm >> 0])
    prob.solve(solver=cp.CLARABEL)
    status = prob.status
    line = f"(U,V,J)=({U},{V},{J}): no-shift {status}"
    if status == "infeasible" or status == "infeasible_inaccurate":
        W = -np.array(prob.constraints[0].dual_value)  # sign convention to check
        MpW, MmW = Mp(W), Mm(W)
        evp = np.linalg.eigvalsh(MpW).min()
        evm = np.linalg.eigvalsh(MmW).min()
        wT = float(np.dot(W, T))
        line += f"  dual: min eig Mp={evp:.3e}, Mm={evm:.3e}, <W,T>={wT:.6f}"
        if evp > 1e-9 and evm > 1e-9 and wT < -1e-9:
            line += "   ==> STRICT dual certificate found"
    print(line)

    # ---- shifted: achievable lambda interval ----
    lam = cp.Variable()
    prob2 = cp.Problem(cp.Minimize(lam),
                       [Lexpr + lam * yN == T, Gp >> 0, Gm >> 0])
    prob2.solve(solver=cp.CLARABEL)
    s1 = prob2.status
    lam_min = prob2.value if s1.endswith("optimal") else None
    prob3 = cp.Problem(cp.Maximize(lam),
                       [Lexpr + lam * yN == T, Gp >> 0, Gm >> 0])
    prob3.solve(solver=cp.CLARABEL)
    s2 = prob3.status
    lam_max = prob3.value if s2.endswith("optimal") else None
    print(f"    shifted lam interval: [{lam_min}, {lam_max}]  ({s1}, {s2})")
