"""Compute exact tables for the no-shift counterexample at (1,1,(6,6,6)).

W: the 17-entry rational operator (from cert_no_shift.json).
MP (6x6 symmetric): MP_ii = <W, diagPF i>, MP_ij = <W, pairPF i j> (i<j).
MM (10x10 symmetric): analogous for the minus sector.
Also <W, tgtL b> for b in 0..5.
LDLT decompositions MP = Lp Dp Lp^T, MM = Lm Dm Lm^T (exact, no pivoting
if possible) giving MP = sum_k dp_k u_k u_k^T with u_k = columns of Lp.
Verify: <W, Hchan G> = sum_ij Gp_ij MP_ij + sum_ij Gm_ij MM_ij >= 0 for PSD G,
and <W, interactionModel> = -999/1000 < 0.
"""
import sys, os, json
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.uvj_psd import (PLUS0, MINUS0, pair_op, ip)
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


diagPL = [pair_op(j, j, -1) for j in PLUS0]
diagML = [pair_op(j, j, +1) for j in MINUS0]
tgtL = [N_OP, D_OP, M_OP, SS[0], SS[1], SS[2]]


def pairP(i, j):
    return pair_op(PLUS0[i], PLUS0[j], -1) if i < j else None


def pairM(i, j):
    return pair_op(MINUS0[i], MINUS0[j], +1) if i < j else None


d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                "cert_no_shift.json")))
Wop = ([[F(0)] * N for _ in range(N)], [[F(0)] * N for _ in range(N)])
for t, x in enumerate(d["W"]):
    if F(x) != 0:
        i, c = divmod(t, 2)
        Wop[c][i // 16][i % 16] = F(x)

wDiagP = [ip(Wop, diagPL[i]) for i in range(6)]
wPairP = [[ip(Wop, pairP(i, j)) if i < j else None for j in range(6)] for i in range(6)]
wDiagM = [ip(Wop, diagML[j]) for j in range(10)]
wPairM = [[ip(Wop, pairM(i, j)) if i < j else None for j in range(10)] for i in range(10)]
wTgt = [ip(Wop, tgtL[b]) for b in range(6)]

print("wDiagP:", [str(x) for x in wDiagP])
print("wPairP (i<j):")
for i in range(6):
    print("  ", [str(wPairP[i][j]) if wPairP[i][j] is not None else "." for j in range(6)])
print("wDiagM:", [str(x) for x in wDiagM])
print("wPairM nonzero (i<j):", [(i, j, str(wPairM[i][j]))
                                for i in range(10) for j in range(i + 1, 10)
                                if wPairM[i][j] != 0])
print("wTgt:", [str(x) for x in wTgt])
val = wTgt[1] + wTgt[2] + 6 * (wTgt[3] + wTgt[4] + wTgt[5])
print("target value D+M+6SS:", str(val))

# MP / MM symmetric tables
MP = [[F(0)] * 6 for _ in range(6)]
for i in range(6):
    MP[i][i] = wDiagP[i]
    for j in range(i + 1, 6):
        MP[i][j] = MP[j][i] = wPairP[i][j]
MM = [[F(0)] * 10 for _ in range(10)]
for i in range(10):
    MM[i][i] = wDiagM[i]
    for j in range(i + 1, 10):
        MM[i][j] = MM[j][i] = wPairM[i][j]


def ldlt(M, n):
    """Exact LDL^T without pivoting; returns (L, D) or None if a pivot is 0."""
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    L = [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
    Dv = [F(0)] * n
    for i in range(n):
        d = A[i][i] - sum(L[i][k] * L[i][k] * Dv[k] for k in range(i))
        if d == 0:
            return None
        Dv[i] = d
        for j in range(i + 1, n):
            l = (A[j][i] - sum(L[j][k] * L[i][k] * Dv[k] for k in range(i))) / d
            L[j][i] = l
    return L, Dv


resP = ldlt(MP, 6)
resM = ldlt(MM, 10)
print("MP LDLT ok:", resP is not None, " pivots:", [str(x) for x in resP[1]] if resP else None)
print("MM LDLT ok:", resM is not None, " pivots:", [str(x) for x in resM[1]] if resM else None)

if resP:
    L, Dv = resP
    # verify MP = L D L^T
    ok = all(MP[i][j] == sum(L[i][k] * Dv[k] * L[j][k] for k in range(6))
             for i in range(6) for j in range(6))
    print("MP = L D L^T verified:", ok)
    print("Lp:", [[str(x) for x in row] for row in L])
    print("Dp:", [str(x) for x in Dv])
if resM:
    L, Dv = resM
    ok = all(MM[i][j] == sum(L[i][k] * Dv[k] * L[j][k] for k in range(10))
             for i in range(10) for j in range(10))
    print("MM = L D L^T verified:", ok)
    print("Lm:", [[str(x) for x in row] for row in L])
    print("Dm:", [str(x) for x in Dv])

# sanity: for the DIAGONAL test witness at this point, <W,Hchan> should be >= 0
# and the shifted witness exists; also verify <W, N> value for reference
print("<W, N>:", str(ip(Wop, N_OP)))
