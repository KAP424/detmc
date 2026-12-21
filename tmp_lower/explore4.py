"""Explore v4: corrected affine solver for the no-shift system."""
import sys, os
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.uvj_psd import (PLUS0, MINUS0, pair_op)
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


def vec(op):
    out = []
    for i in range(N):
        for j in range(N):
            out.append(op[0][i][j])
            out.append(op[1][i][j])
    return out


def h_int(U, V, J):
    H = addop(scaleop(D_OP, U), scaleop(M_OP, V))
    for k in range(3):
        H = addop(H, scaleop(SS[k], J[k]))
    return H


PVAR = [(ia, ib) for ia in range(6) for ib in range(ia, 6)]
MVAR = [(ia, ib) for ia in range(10) for ib in range(ia, 10)]


def gen_col(sector, ia, ib):
    sign = -1 if sector == "p" else 1
    lst = PLUS0 if sector == "p" else MINUS0
    j, k = lst[ia], lst[ib]
    if ia == ib:
        return pair_op(j, j, sign)
    return scaleop(pair_op(j, k, sign), F(2))


cols = [vec(gen_col("p", ia, ib)) for (ia, ib) in PVAR] + \
       [vec(gen_col("m", ia, ib)) for (ia, ib) in MVAR]
NC = len(cols)
M = len(cols[0])


def analyze(cols, y):
    """Eliminate [cols; y] over operator columns only.
    Returns (feasible, particular, kernel, cert_row).
    cert_row: w (over operators) with w.cols = 0 and w.y != 0, if infeasible."""
    A = [list(c) + [F(0)] for c in cols]
    A.append(list(y))
    piv = []
    r = 0
    for c in range(M):
        p = None
        for rr in range(r, len(A)):
            if A[rr][c] != 0:
                p = rr
                break
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        q = A[r][c]
        A[r] = [x / q for x in A[r]]
        for rr in range(len(A)):
            if rr != r and A[rr][c] != 0:
                f_ = A[rr][c]
                A[rr] = [a - f_ * b for a, b in zip(A[rr], A[r])]
        piv.append(c)
        r += 1
        if r == len(A):
            break
    last = A[-1]
    resid = any(last[c] != 0 for c in range(M))
    if resid:
        # certificate: the y-row (before normalization it was y minus span parts)
        # scaled: we need w with w.cols=0, w.y != 0.  The eliminated y-row is
        # (1/s)*w applied... instead: take the un-normalized elimination history.
        return False, None, None, last[:M]
    xp = [F(0)] * NC
    for r_, c in enumerate(piv):
        if c < NC:
            xp[c] = last[c]
    free = [c for c in range(NC) if c not in piv]
    ker = []
    for fc in free:
        v = [F(0)] * NC
        v[fc] = F(1)
        for r_, c in enumerate(piv):
            if c < NC:
                v[c] = -A[r_][fc]
        ker.append(v)
    return True, xp, ker, None


def psd_exact(G, n):
    Mx = [[G[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        p = max(range(i, n), key=lambda r: abs(Mx[r][r]))
        if Mx[p][p] == 0:
            for r2 in range(i, n):
                for c2 in range(i, n):
                    if Mx[r2][c2] != 0:
                        return False
            return True
        if p != i:
            Mx[i], Mx[p] = Mx[p], Mx[i]
            for r2 in range(n):
                Mx[r2][i], Mx[r2][p] = Mx[r2][p], Mx[r2][i]
        d = Mx[i][i]
        if d < 0:
            return False
        for r2 in range(i + 1, n):
            f_ = Mx[r2][i] / d
            for c2 in range(i + 1, n):
                Mx[r2][c2] -= f_ * Mx[i][c2]
            Mx[r2][i] = F(0)
    return True


points = [
    (F(1), F(1), (F(6), F(6), F(6))),
    (F(1), F(-1), (F(6), F(6), F(6))),
    (F(1), F(-1), (F(-8, 3), F(16, 3), F(16, 3))),
    (F(0), F(-1), (F(2), F(2), F(2))),
    (F(-1), F(0), (F(4), F(4), F(4))),
    (F(1, 2), F(-2, 3), (F(1), F(5, 2), F(3))),
]
for (U, V, J) in points:
    y = vec(h_int(U, V, J))
    ok, xp, ker, cert = analyze(cols, y)
    print(f"(U,V,J)=({U},{V},{tuple(str(x) for x in J)}): feasible={ok}, ker dim={0 if ker is None else len(ker)}")
    if ok and xp is not None:
        if len(ker) == 0:
            Gp = [[F(0)] * 6 for _ in range(6)]
            Gm = [[F(0)] * 10 for _ in range(10)]
            for k, (ia, ib) in enumerate(PVAR):
                Gp[ia][ib] = Gp[ib][ia] = xp[k]
            for k, (ia, ib) in enumerate(MVAR):
                Gm[ia][ib] = Gm[ib][ia] = xp[len(PVAR) + k]
            print("   unique sol PSD:", psd_exact(Gp, 6), psd_exact(Gm, 10))
            print("   Gp diag:", [str(Gp[i][i]) for i in range(6)])
    if not ok:
        print("   cert row nonzero entries (op vectorization):",
              sum(1 for x in cert if x != 0))
