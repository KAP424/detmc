# Emit Lean literal sparse caches: bilCache (16), qCache (16), s1Cache/s2Cache (3+3),
# and the T1 pairing table qSqPairM (6x16).
import importlib.util, sys
from fractions import Fraction as F

spec = importlib.util.spec_from_file_location("probe", r"D:\lean\detmc\verify_car\uvj_products_probe.py")
m = importlib.util.module_from_spec(spec); sys.modules["probe"] = m; spec.loader.exec_module(m)
from probe import N, ANN, BIL, QQ, tgtQ, S1, S2, p1_2, p2_2, kron2, cscale, P2, plusLab, minusLab, innerQ, tgtDiagP, tgtDiagM

PC = {}
def pc(a, b):
    if (a, b) not in PC:
        PC[(a, b)] = __import__("probe").pairCross(a, b)
    return PC[(a, b)]

def rat(x):
    if x == 0: return "0"
    if x.denominator == 1: return str(x.numerator)
    return "(%d/%d)" % (x.numerator, x.denominator)

def sparse_lean(sp):
    return ", ".join("E %d %d %s %s" % (i, j, rat(r), rat(im)) for (i, j, r, im) in sp)

def sparse_of_mat(Ar, Ai=None):
    out = []
    for i in range(N):
        for j in range(N):
            r = Ar[i][j]
            im = Ai[i][j] if Ai is not None else F(0)
            if r != 0 or im != 0:
                out.append((i, j, r, im))
    return out

print("-- bilCache --")
lines = []
for i in range(4):
    for j in range(4):
        sp = sparse_of_mat(BIL[i][j])
        lines.append("  | %d, %d => [%s]" % (i, j, sparse_lean(sp)))
print("\n".join(lines))

print("-- qCache --")
lines = []
for k in range(16):
    sp = sparse_of_mat(*QQ(k))
    lines.append("  | %d => [%s]" % (k, sparse_lean(sp)))
print("\n".join(lines))

print("-- s1Cache --")
lines = []
for k in range(3):
    sp = sparse_of_mat(*S1(k))
    lines.append("  | %d => [%s]" % (k, sparse_lean(sp)))
print("\n".join(lines))
print("-- s2Cache --")
lines = []
for k in range(3):
    sp = sparse_of_mat(*S2(k))
    lines.append("  | %d => [%s]" % (k, sparse_lean(sp)))
print("\n".join(lines))

print("-- qSqPairM (T1) --")
T1 = [[innerQ(tgtQ[b], pc(k, k)) for k in range(16)] for b in range(6)]
for b in range(6):
    print("  [%s]" % ", ".join(rat(x) for x in T1[b]))
