"""Explore v5: direct verification of the no-shift solution + channel rank."""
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


def subop(A, B):
    return addop(A, scaleop(B, F(-1)))


def eqop(A, B):
    return all(A[0][i][j] == B[0][i][j] and A[1][i][j] == B[1][i][j]
               for i in range(N) for j in range(N))


def h_int(U, V, J):
    H = addop(scaleop(D_OP, U), scaleop(M_OP, V))
    for k in range(3):
        H = addop(H, scaleop(SS[k], J[k]))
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


def channel_from(Gp, Gm):
    out = zop()
    for (ia, ib) in PVAR:
        if Gp[ia][ib] != 0:
            out = addop(out, scaleop(gen_op("p", ia, ib), Gp[ia][ib]))
    for (ia, ib) in MVAR:
        if Gm[ia][ib] != 0:
            out = addop(out, scaleop(gen_op("m", ia, ib), Gm[ia][ib]))
    return out


# rank of the channel map: put the 76 generators through elimination as OPS
import itertools
gens = [gen_op("p", ia, ib) for (ia, ib) in PVAR] + \
       [gen_op("m", ia, ib) for (ia, ib) in MVAR]


def vec(op):
    out = []
    for i in range(N):
        for j in range(N):
            out.append(op[0][i][j])
            out.append(op[1][i][j])
    return out


def rank(rows):
    M_ = [list(r) for r in rows]
    ncol = len(M_[0])
    piv = []
    r = 0
    for c in range(ncol):
        p = None
        for rr in range(r, len(M_)):
            if M_[rr][c] != 0:
                p = rr
                break
        if p is None:
            continue
        M_[r], M_[p] = M_[p], M_[r]
        q = M_[r][c]
        M_[r] = [x / q for x in M_[r]]
        for rr in range(len(M_)):
            if rr != r and M_[rr][c] != 0:
                f_ = M_[rr][c]
                M_[rr] = [a - f_ * b for a, b in zip(M_[rr], M_[r])]
        piv.append(c)
        r += 1
        if r == len(M_):
            break
    return piv


piv = rank([vec(g) for g in gens])
print("channel-map rank:", len(piv))
print("pivot columns (first 10):", piv[:10])

# particular solution from explore4's xp: reconstruct and CHECK directly
# rerun the affine solve quickly (same as explore4 but with direct check)
cols = [vec(g) for g in gens]
NC = len(cols)
Mlen = len(cols[0])


def solve(cols, y):
    A = [list(c) + [F(0)] for c in cols]
    A.append(list(y))
    piv = []
    r = 0
    for c in range(Mlen):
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
    resid = any(last[c] != 0 for c in range(Mlen))
    if resid:
        return None, None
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
    return xp, ker


U, V, J = F(1), F(1), (F(6), F(6), F(6))
y = vec(h_int(U, V, J))
xp, ker = solve(cols, y)
print("feasible:", xp is not None, "ker dim:", len(ker))
# DIRECT CHECK of the particular solution
Gp = [[F(0)] * 6 for _ in range(6)]
Gm = [[F(0)] * 10 for _ in range(10)]
for k, (ia, ib) in enumerate(PVAR):
    Gp[ia][ib] = Gp[ib][ia] = xp[k]
for k, (ia, ib) in enumerate(MVAR):
    Gm[ia][ib] = Gm[ib][ia] = xp[len(PVAR) + k]
lhs = channel_from(Gp, Gm)
print("particular solution reproduces target:", eqop(lhs, h_int(U, V, J)))
print("Gp diag:", [str(Gp[i][i]) for i in range(6)])
print("Gm diag:", [str(Gm[j][j]) for j in range(10)])
# check a few kernel vectors really kill everything
bad = 0
for v in ker[:5]:
    op = zop()
    for k, (ia, ib) in enumerate(PVAR):
        if v[k] != 0:
            op = addop(op, scaleop(gen_op("p", ia, ib), v[k]))
    for k, (ia, ib) in enumerate(MVAR):
        if v[len(PVAR) + k] != 0:
            op = addop(op, scaleop(gen_op("m", ia, ib), v[len(PVAR) + k]))
    if not eqop(op, zop()):
        bad += 1
print("kernel vectors verified zero (first 5):", 5 - bad, "/ 5")
