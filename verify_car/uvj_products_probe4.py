# Uniform-scaling hypothesis check for pairP0/pairM0 (reuses probe3 parser pieces).
import re, importlib.util, sys
from fractions import Fraction as F

src = open(r"D:\lean\detmc\verify_car\uvj_products_probe3.py", encoding="utf-8").read()
src = src.split('print("diagPL exact')[0]
g = {}
exec(src, g)
pairP0, pairM0 = g["pairP0"], g["pairM0"]
pairCross, plusLab, minusLab, N, dense, cscale = g["pairCross"], g["plusLab"], g["minusLab"], g["N"], g["dense"], g["cscale"]

def cmpeq(A, B):
    return all(A[i][j] == B[i][j] for i in range(N) for j in range(N))

okP = okM = True
for (a, b), lhs in sorted(pairP0.items()):
    rR, rI = dense(cscale(F(-1, 2), pairCross(plusLab[a], plusLab[b])))
    if lhs is None or not cmpeq(lhs, rR) or any(v != 0 for row in rI for v in row):
        okP = False
        print("pairP0 -(1/2) mismatch", a, b,
              [(r, c, str(lhs[r][c]), str(rR[r][c])) for r in range(N) for c in range(N) if lhs[r][c] != rR[r][c]][:6])
for (a, b), lhs in sorted(pairM0.items()):
    rR, rI = dense(cscale(F(1, 2), pairCross(minusLab[a], minusLab[b])))
    if lhs is None or not cmpeq(lhs, rR) or any(v != 0 for row in rI for v in row):
        okM = False
        print("pairM0 +(1/2) mismatch", a, b,
              [(r, c, str(lhs[r][c]), str(rR[r][c])) for r in range(N) for c in range(N) if lhs[r][c] != rR[r][c]][:6])
print("UNIFORM: pairP0 = -(1/2) pc:", okP, " pairM0 = +(1/2) pc:", okM)
