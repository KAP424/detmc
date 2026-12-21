# Operator-level check: Hchan Gp Gm == -sum_ij Gp_ij Q_pi Q_pj + sum_ij Gm_ij Q_mi Q_mj
# for random symmetric Gp, Gm, using the parsed literal tables (full re/im).
import re, random, importlib.util, sys
from fractions import Fraction as F

spec = importlib.util.spec_from_file_location("probe", r"D:\lean\detmc\verify_car\uvj_products_probe.py")
m = importlib.util.module_from_spec(spec); sys.modules["probe"] = m; spec.loader.exec_module(m)
from probe import N, QQ, cadd, cmul, cscale, plusLab, minusLab, gramM, coeffM

src5 = open(r"D:\lean\detmc\verify_car\uvj_products_probe5.py", encoding="utf-8").read()
src5 = src5.split('print("pairP0 cases')[0]
g5 = {}
exec(src5, g5)
pairP0 = g5["pairP0"]   # (a,b) -> [realBlock, imagBlock]
pairM0 = g5["pairM0"]
diagPL = g5["parse_matrix_blocks"](r"D:\lean\detmc\Detmc\UVJGramLiterals.lean", "diagPL", 6)
diagML = g5["parse_matrix_blocks"](r"D:\lean\detmc\Detmc\UVJGramLiterals.lean", "diagML", 10)

def blocks_to_cmat(blocks):
    re = blocks[0]
    im = blocks[1] if len(blocks) > 1 else [[F(0)] * N for _ in range(N)]
    return (re, im)

def diagPL_cmat(i):
    return (diagPL[i], [[F(0)] * N for _ in range(N)])

def diagML_cmat(j):
    return (diagML[j], [[F(0)] * N for _ in range(N)])

def mat_eq(A, B):
    Ar, Ai = A; Br, Bi = B
    Ai = Ai if Ai is not None else [[F(0)] * N for _ in range(N)]
    Bi = Bi if Bi is not None else [[F(0)] * N for _ in range(N)]
    return all(Ar[i][j] == Br[i][j] and Ai[i][j] == Bi[i][j] for i in range(N) for j in range(N))

def Hchan(Gp, Gm):
    acc = (None, None)  # accumulate with cadd
    Z = ([[F(0)] * N for _ in range(N)], [[F(0)] * N for _ in range(N)])
    acc = Z
    for i in range(6):
        for j in range(6):
            term = None
            if i == j:
                term = cscale(Gp[i][j], diagPL_cmat(i))
            elif i < j:
                term = cscale(2 * Gp[i][j], blocks_to_cmat(pairP0[(i, j)]))
            if term is not None:
                acc = cadd(acc, term)
    for a in range(10):
        for b in range(10):
            term = None
            if a == b:
                term = cscale(Gm[a][b], diagML_cmat(a))
            elif a < b:
                term = cscale(2 * Gm[a][b], blocks_to_cmat(pairM0[(a, b)]))
            if term is not None:
                acc = cadd(acc, term)
    return acc

def gramChannel(Gp, Gm):
    acc = (None, None)
    Z = ([[F(0)] * N for _ in range(N)], [[F(0)] * N for _ in range(N)])
    acc = Z
    for i in range(6):
        for j in range(6):
            acc = cadd(acc, cscale(-Gp[i][j], cadd(cmul(QQ(plusLab[i]), QQ(plusLab[j])), cmul(QQ(plusLab[j]), QQ(plusLab[i])))))
    for a in range(10):
        for b in range(10):
            acc = cadd(acc, cscale(Gm[a][b], cadd(cmul(QQ(minusLab[a]), QQ(minusLab[b])), cmul(QQ(minusLab[b]), QQ(minusLab[a])))))
    return acc

def qqSum(Gp, Gm):
    # -sum Gp_ij Q_pi Q_pj + sum Gm_ij Q_mi Q_mj  (ordered Q products, no pairCross)
    Z = ([[F(0)] * N for _ in range(N)], [[F(0)] * N for _ in range(N)])
    acc = Z
    for i in range(6):
        for j in range(6):
            acc = cadd(acc, cscale(-Gp[i][j], cmul(QQ(plusLab[i]), QQ(plusLab[j]))))
    for a in range(10):
        for b in range(10):
            acc = cadd(acc, cscale(Gm[a][b], cmul(QQ(minusLab[a]), QQ(minusLab[b]))))
    return acc

def pcSumHalf(Gp, Gm):
    # -(1/2) sum Gp_ij pc + (1/2) sum Gm_ij pc
    Z = ([[F(0)] * N for _ in range(N)], [[F(0)] * N for _ in range(N)])
    acc = Z
    h = F(1, 2)
    for i in range(6):
        for j in range(6):
            acc = cadd(acc, cscale(-h * Gp[i][j], cadd(cmul(QQ(plusLab[i]), QQ(plusLab[j])), cmul(QQ(plusLab[j]), QQ(plusLab[i])))))
    for a in range(10):
        for b in range(10):
            acc = cadd(acc, cscale(h * Gm[a][b], cadd(cmul(QQ(minusLab[a]), QQ(minusLab[b])), cmul(QQ(minusLab[b]), QQ(minusLab[a])))))
    return acc

random.seed(20261221)
all_ok = True
for trial in range(3):
    def rand_symm(n):
        A = [[F(random.randint(-4, 4), random.randint(1, 3)) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(i):
                A[i][j] = A[j][i]
        return A
    Gp = rand_symm(6); Gm = rand_symm(10)
    ok = mat_eq(Hchan(Gp, Gm), pcSumHalf(Gp, Gm))
    ok2 = mat_eq(Hchan(Gp, Gm), qqSum(Gp, Gm))
    all_ok = all_ok and ok and ok2
    print("trial", trial, "Hchan == (1/2)pcSum:", ok, " Hchan == -QQsum+QQsum:", ok2)

# also the Fock-coordinates projection via gramM: innerQ(tgtQ a, gramChannel) should
# equal sum_i Gp_ii tgtDiagP[a][i] + sum_j Gm_jj tgtDiagM[a][j]
from probe import innerQ, tgtQ, tgtDiagP, tgtDiagM
PCc = {}
def pc(a, b):
    if (a, b) not in PCc:
        PCc[(a, b)] = cadd(cmul(QQ(a), QQ(b)), cmul(QQ(b), QQ(a)))
    return PCc[(a, b)]
random.seed(7)
Gp = [[F(random.randint(-3, 3)) for _ in range(6)] for _ in range(6)]
for i in range(6):
    for j in range(i):
        Gp[i][j] = Gp[j][i]
Gm = [[F(random.randint(-3, 3)) for _ in range(10)] for _ in range(10)]
for i in range(10):
    for j in range(i):
        Gm[i][j] = Gm[j][i]
gc = pcSumHalf(Gp, Gm)
ok = True
for a in range(6):
    lhs = innerQ(tgtQ[a], gc)
    rhs = sum(Gp[i][i] * tgtDiagP[a][i] for i in range(6)) + sum(Gm[j][j] * tgtDiagM[a][j] for j in range(10))
    if lhs != rhs:
        ok = False
        print("proj mismatch", a, lhs, rhs)
print("projection == Gp diag tgtDiagP + Gm diag tgtDiagM:", ok)
