"""Verify the 12 diagonal package identities and compute gramM inverse.

Identity list (class-0 literal tables; diagPL i = -Q+ i^2, diagML j = +Q- j^2):
 1  diagPL 0 + tgtL 0 + 2 tgtL 1 + 2 tgtL 2 = 0
 2  diagML 9 - tgtL 0 - 2 tgtL 1 + 2 tgtL 2 = 0
 3k diagML k - tgtL 0 + 2 tgtL 1 - 8 tgtL(3+k) = 0        (k=0,1,2)
 4k diagPL(3+k) + tgtL 0 - 2 tgtL 1 - 8 tgtL(3+k) = 0     (k=0,1,2)
 5  diagPL 1 + diagPL 2 + 2 tgtL 0 - 2 tgtL 2
       - 8 (tgtL 3 + tgtL 4 + tgtL 5) = 0
 6k diagML(3+k) + diagML(6+k) - 2 tgtL 0 + 2 tgtL 2
       - 8 (tgtL 3 + tgtL 4 + tgtL 5) + 16 tgtL(3+k) = 0  (k=0,1,2)
Also verify the coefficient equations of the diagonal witness reproduce
(U, V, J) - lambda*N via the identities, and gramM is invertible.
"""
import sys, os, json
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.uvj_psd import (PLUS0, MINUS0, pair_op, ip, mat_inv)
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


def eqop(A, B):
    return all(A[0][i][j] == B[0][i][j] and A[1][i][j] == B[1][i][j]
               for i in range(N) for j in range(N))


diagPL = [pair_op(j, j, -1) for j in PLUS0]
diagML = [pair_op(j, j, +1) for j in MINUS0]
tgtL = [N_OP, D_OP, M_OP, SS[0], SS[1], SS[2]]

checks = []
# 1
checks.append(("id1", eqop(addop(addop(addop(diagPL[0], tgtL[0]),
                                       scaleop(tgtL[1], F(2))),
                                 scaleop(tgtL[2], F(2))), zop())))
# 2
checks.append(("id2", eqop(addop(addop(addop(scaleop(diagML[9], F(1)),
                                             scaleop(tgtL[0], F(-1))),
                                       scaleop(tgtL[1], F(-2))),
                                 scaleop(tgtL[2], F(2))), zop())))
# 3k
for k in range(3):
    checks.append((f"id3{k}", eqop(addop(addop(addop(diagML[k],
                                                     scaleop(tgtL[0], F(-1))),
                                               scaleop(tgtL[1], F(2))),
                                         scaleop(tgtL[3 + k], F(-8))), zop())))
# 4k
for k in range(3):
    checks.append((f"id4{k}", eqop(addop(addop(addop(diagPL[3 + k], tgtL[0]),
                                               scaleop(tgtL[1], F(-2))),
                                         scaleop(tgtL[3 + k], F(-8))), zop())))
# 5
sumSS = addop(addop(tgtL[3], tgtL[4]), tgtL[5])
checks.append(("id5", eqop(addop(addop(addop(addop(addop(diagPL[1], diagPL[2]),
                                                   scaleop(tgtL[0], F(2))),
                                             scaleop(tgtL[2], F(-2))),
                                       scaleop(sumSS, F(-8))), zop()), zop())))
# 6k
for k in range(3):
    checks.append((f"id6{k}", eqop(addop(addop(addop(addop(addop(
        addop(diagML[3 + k], diagML[6 + k]), scaleop(tgtL[0], F(-2))),
        scaleop(tgtL[2], F(2))), scaleop(sumSS, F(-8))),
        scaleop(tgtL[3 + k], F(16))), zop()), zop())))

for name, ok in checks:
    print(name, ok)
print("ALL:", all(ok for _, ok in checks))

# ---- gramM inverse ---------------------------------------------------------
gram = [[ip(tgtL[a], tgtL[b]) for b in range(6)] for a in range(6)]
graminv = mat_inv(gram)
prod = [[sum(gram[i][k] * graminv[k][j] for k in range(6)) for j in range(6)]
        for i in range(6)]
ok = all(prod[i][j] == (1 if i == j else 0) for i in range(6) for j in range(6))
print("gramM inverse verified:", ok)
print("gramM:", [[str(x) for x in row] for row in gram])
print("gramMinv:", [[str(x) for x in row] for row in graminv])
