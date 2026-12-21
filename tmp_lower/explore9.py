"""Explore v9: per-sector block analysis - where does the target escape the
generator span?  For each particle-number sector (1,2,3,4), compute the rank
of the generator blocks and whether the target block lies in their span.
If not, a certificate supported on that block exists."""
import sys, os
import numpy as np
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


GEN = [gen_op("p", ia, ib) for (ia, ib) in PVAR] + \
      [gen_op("m", ia, ib) for (ia, ib) in MVAR]

states_by_n = {n: [s for s in range(16) if bin(s).count('1') == n] for n in range(5)}


def block(op, n):
    sts = states_by_n[n]
    m = len(sts)
    B = np.zeros((m, m), dtype=complex)
    for i, si in enumerate(sts):
        for j, sj in enumerate(sts):
            B[i, j] = complex(op[0][si][sj], op[1][si][sj])
    return B


def herm_vec(B):
    m = B.shape[0]
    v = []
    for i in range(m):
        assert abs(B[i, i].imag) < 1e-12
        v.append(B[i, i].real)
    for i in range(m):
        for j in range(i + 1, m):
            v.append(B[i, j].real)
            v.append(B[i, j].imag)
    return np.array(v)


def in_span(rows, y, tol=1e-9):
    """exact-ish span test over floats via row reduction"""
    A = np.array(rows, dtype=float)
    b = np.array(y, dtype=float)
    # least squares residual
    x, res, rank, sv = np.linalg.lstsq(A.T, b, rcond=None)
    resid = A.T @ x - b
    return np.abs(resid).max() < tol, rank


for n in (1, 2, 3, 4):
    dim = herm_vec(block(GEN[0], n)).shape[0]
    Gb = [herm_vec(block(g, n)) for g in GEN]
    U0, V0, J0 = 1.0, 1.0, (6.0, 6.0, 6.0)
    Tb = herm_vec(block(h_int(U0, V0, J0), n))
    ok, rank = in_span(Gb, Tb)
    print(f"sector n={n}: block dim {dim}, generator rank {rank}, target in span: {ok}")
