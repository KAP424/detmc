"""Explore v3: affine solution space of the no-shift linear system.

Solve L(Gp, Gm) = interactionModel U V J exactly (Fractions), where L is the
class-0 channel map (diag + factor-2 upper-triangle pair structure, matching
Lean's Hchan).  Report the solution-space dimension; if 0, extract the unique
solution and test PSD exactly.  Also test the shifted system (with lambda*N).
"""
import sys, os
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.uvj_psd import (PLUS0, MINUS0, pair_op)
from experiments.uvj_gram import D_OP, M_OP, SS

N = 16
NV = 2 * N * N  # real vectorization dimension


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


# variables: Gp upper triangle incl diag (21), Gm upper triangle incl diag (55)
PVAR = [(ia, ib) for ia in range(6) for ib in range(ia, 6)]
MVAR = [(ia, ib) for ia in range(10) for ib in range(ia, 10)]
NVARS = len(PVAR) + len(MVAR)
print("vars:", NVARS, "(Gp:", len(PVAR), "Gm:", len(MVAR), ")")


def gen_col(sector, ia, ib):
    """Channel operator contributed by variable (ia<=ib) of the given sector.
    Lean Hchan: diagonal term G ii * diag, off-diagonal 2 * G ij * pair_ij."""
    sign = -1 if sector == "p" else 1
    lst = PLUS0 if sector == "p" else MINUS0
    j, k = lst[ia], lst[ib]
    if ia == ib:
        return pair_op(j, j, sign)
    return scaleop(pair_op(j, k, sign), F(2))


cols = []
for (ia, ib) in PVAR:
    cols.append(vec(gen_col("p", ia, ib)))
for (ia, ib) in MVAR:
    cols.append(vec(gen_col("m", ia, ib)))


def solve_affine(cols, y):
    """Solve sum t_k cols[k] = y.  Returns (particular, kernel basis) or None."""
    m = len(cols[0])
    A = [list(c) + [F(0)] for c in cols]
    A.append(list(y) + [F(1)])
    # elimination
    M = [list(r) for r in A]
    piv = []
    r = 0
    for c in range(m + 1):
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
                f_ = M[rr][c]
                M[rr] = [a - f_ * b for a, b in zip(M[rr], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    # consistency: the augmented column must not be a pivot
    if (m) in piv:
        return None
    # particular solution: set free vars = 0
    xp = [F(0)] * len(cols)
    for r_, c in enumerate(piv):
        if c < len(cols):
            xp[c] = M[r_][m]
    # kernel: free columns
    free = [c for c in range(len(cols)) if c not in piv]
    ker = []
    for fc in free:
        v = [F(0)] * len(cols)
        v[fc] = F(1)
        for r_, c in enumerate(piv):
            if c < len(cols):
                v[c] = -M[r_][fc]
        ker.append(v)
    return xp, ker, piv


def is_psd_diag_free(G, n):
    """Exact PSD test for small rational symmetric matrix via Sylvester
    (leading principal minors) - valid for PSD? No! Sylvester only for PD.
    Use Cholesky-like LDL^T: PSD iff all D >= 0 in LDL^T with pivoting."""
    M = [list(row) for row in G]
    for i in range(n):
        # pivot on largest |M[i][j]| for j >= i in row i diagonal search
        if M[i][i] == 0:
            # look for a nonzero diagonal later
            p = None
            for r2 in range(i + 1, n):
                if M[r2][r2] != 0:
                    p = r2
                    break
            if p is None:
                # check remaining block is zero
                for r2 in range(i, n):
                    for c2 in range(i, n):
                        if M[r2][c2] != 0:
                            return False  # nonzero off-diag with zero diag -> not PSD
                return True
            M[i], M[p] = M[p], M[i]
            for r2 in range(n):
                M[r2].insert(0, M[r2].pop(p))
                # careful: we permuted columns; simpler: swap columns p,i
            # redo column swap properly
        # LDLT step
        d = M[i][i]
        if d < 0:
            return False
        if d == 0:
            # row/col i must be entirely zero
            for r2 in range(i, n):
                if M[r2][i] != 0 or M[i][r2] != 0:
                    return False
            continue
        for r2 in range(i + 1, n):
            f_ = M[r2][i] / d
            for c2 in range(i, n):
                M[r2][c2] -= f_ * M[i][c2]
                M[c2][r2] = M[r2][c2]
    return True


def psd_exact(G, n):
    """PSD test via rational LDL^T with full symmetric pivoting."""
    M = [[G[i][j] for j in range(n)] for i in range(n)]
    idx = list(range(n))
    for i in range(n):
        # find pivot: max diagonal among remaining
        p = max(range(i, n), key=lambda r: abs(M[r][r]))
        if M[p][p] == 0:
            # all remaining diag zero -> remaining block must be zero
            for r2 in range(i, n):
                for c2 in range(i, n):
                    if M[r2][c2] != 0:
                        return False
            return True
        if p != i:
            M[i], M[p] = M[p], M[i]
            for r2 in range(n):
                M[r2][i], M[r2][p] = M[r2][p], M[r2][i]
            idx[i], idx[p] = idx[p], idx[i]
        d = M[i][i]
        if d < 0:
            return False
        for r2 in range(i + 1, n):
            f_ = M[r2][i] / d
            for c2 in range(i + 1, n):
                M[r2][c2] -= f_ * M[i][c2]
            M[r2][i] = F(0)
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
    res = solve_affine(cols, y)
    if res is None:
        print(f"(U,V,J)=({U},{V},{J}): no-shift linear system INFEASIBLE")
        continue
    xp, ker, piv = res
    print(f"(U,V,J)=({U},{V},{J}): solution space dim = {len(ker)}")
    if len(ker) == 0:
        Gp = [[F(0)] * 6 for _ in range(6)]
        Gm = [[F(0)] * 10 for _ in range(10)]
        for k, (ia, ib) in enumerate(PVAR):
            Gp[ia][ib] = Gp[ib][ia] = xp[k]
        for k, (ia, ib) in enumerate(MVAR):
            Gm[ia][ib] = Gm[ib][ia] = xp[len(PVAR) + k]
        okp = psd_exact(Gp, 6)
        okm = psd_exact(Gm, 10)
        print("   unique solution PSD:", okp, okm)
        if not (okp and okm):
            print("   Gp:", [[str(x) for x in row] for row in Gp])
            print("   Gm:", [[str(x) for x in row] for row in Gm])
