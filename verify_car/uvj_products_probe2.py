# Part 2: sparse forms of Q_k / tgtQ_b, bilSparse cross-check, T1 vs tgtDiagP/M,
# Fock-side identities (Q12 = densityDiff, observables, squares).
from fractions import Fraction as F
import importlib.util, sys

spec = importlib.util.spec_from_file_location("probe", r"D:\lean\detmc\verify_car\uvj_products_probe.py")
m = importlib.util.module_from_spec(spec)
sys.modules["probe"] = m
spec.loader.exec_module(m)

from probe import (N, ANN, BIL, I2, X2, Z2, Y2i, P2, kron2, cmul, cadd, cscale, P4,
                   liftM, QAB, QQ, numMode, n1, n2, Dq, Mq, Nq, p1_2, p2_2, S1, S2, SSq,
                   tgtQ, pairCross, innerQ, plusLab, minusLab, gramM, coeffM, tgtDiagP,
                   tgtDiagM, testQ, wPM, wMM, eye)

PC = {}
def pc(a, b):
    if (a, b) not in PC:
        PC[(a, b)] = pairCross(a, b)
    return PC[(a, b)]
TQ = [testQ(f) for f in range(16)]

def sparse_of(A):
    Ar, Ai = A
    out = []
    for i in range(N):
        for j in range(N):
            r = Ar[i][j]
            im = (Ai[i][j] if Ai is not None else F(0))
            if r != 0 or im != 0:
                out.append((i, j, r, im))
    return out

def dense_of_sparse(sp):
    R = [[F(0)]*N for _ in range(N)]
    I = [[F(0)]*N for _ in range(N)]
    for (i, j, r, im) in sp:
        R[i][j] += r
        I[i][j] += im
    return (R, I)

print("== sparse Q_k ==")
qSparse = {}
for k in range(16):
    sp = sparse_of(QQ(k))
    qSparse[k] = sp
    assert dense_of_sparse(sp) == QQ(k)
    print("k=%2d (%d entries):" % (k, len(sp)), [(i, j, str(r), str(im)) for (i, j, r, im) in sp])

print("== sparse tgtQ_b ==")
tSparse = {}
for b in range(6):
    sp = sparse_of(tgtQ[b])
    tSparse[b] = sp
    assert dense_of_sparse(sp) == tgtQ[b]
    print("b=%d (%d entries):" % (b, len(sp)), [(i, j, str(r), str(im)) for (i, j, r, im) in sp])

print("== bilSparse check ==")
# bil(i,j): entries at (a,b) with bit j of b set, bit i of b clear, a = b - 2^j + 2^i,
# value sign_i(a)*sign_j(b), sign_m(x) = (-1)^{#{r<m: bit r of x}}
def sgn(m_, x):
    c = sum((x >> r) & 1 for r in range(m_))
    return F(-1) if c % 2 == 1 else F(1)

ok = True
for i in range(4):
    for j in range(4):
        sp = []
        for b in range(N):
            if (b >> j) & 1 and not ((b >> i) & 1) and i != j:
                a = b - (1 << j) + (1 << i)
                sp.append((a, b, sgn(i, a) * sgn(j, b), F(0)))
        if i == j:
            sp = [(b, b, F(1), F(0)) for b in range(N) if (b >> i) & 1]
        d = dense_of_sparse(sp)[0]
        bad = [(r, c) for r in range(N) for c in range(N) if d[r][c] != BIL[i][j][r][c]]
        if bad:
            ok = False
            print("bilSparse mismatch", i, j, bad[:6])
print("bilSparse formula ok:", ok)

print("== T1 vs tgtDiagP/M ==")
T1 = [[innerQ(tgtQ[b], pc(k, k)) for k in range(16)] for b in range(6)]
allok = True
for b in range(6):
    for i in range(6):
        if T1[b][plusLab[i]] != -2 * tgtDiagP[b][i]:
            allok = False; print("T1/P mismatch", b, i, T1[b][plusLab[i]], -2*tgtDiagP[b][i])
    for j in range(10):
        if T1[b][minusLab[j]] != 2 * tgtDiagM[b][j]:
            allok = False; print("T1/M mismatch", b, j, T1[b][minusLab[j]], 2*tgtDiagM[b][j])
print("T1 = -2 tgtDiagP / +2 tgtDiagM on labels:", allok)
print("T1 rows:")
for b in range(6):
    print(" ", [str(x) for x in T1[b]])

print("== Hchan decomposition (needs literal tables; verified in Lean later) ==")

# ---------- Fock side ----------
# Fock.State = Fin 4 x Fin 4, local basis {0,1,2,3} = {empty, up, down, doublon}
# number = diag(0,1,1,2); doublon = diag(0,0,0,1)
# total M = M kron I + I kron M ; left k = spin_k kron I ; right k = I kron spin_k
# ketStateEquiv i = (i % 4, i // 4): Fock entry (s1,s2),(t1,t2) = A[s1+4*s2, t1+4*t2]
number = [[F(0),F(0),F(0),F(0)],[F(0),F(1),F(0),F(0)],[F(0),F(0),F(1),F(0)],[F(0),F(0),F(0),F(2)]]
doublon = [[F(0),F(0),F(0),F(0)],[F(0),F(0),F(0),F(0)],[F(0),F(0),F(0),F(0)],[F(0),F(0),F(0),F(1)]]
def kron(A, B):
    # index (i1,i2) -> i1*4+i2  (A on first component)
    n = 4
    out = [[F(0)]*16 for _ in range(16)]
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(n):
                    out[a*4+b][c*4+d] = A[a][c]*B[b][d]
    return out
def mkron(A, B):
    return [[A[i//4][j//4]*B[i%4][j%4] for j in range(16)] for i in range(16)]
I4 = eye(4)
def total(M):
    return [[mkron(M, I4)[i][j] + mkron(I4, M)[i][j] for j in range(16)] for i in range(16)]
pauli = [None, [[F(0),F(1)],[F(1),F(0)]], [[F(0),F(-1)],[F(1),F(0)]], [[F(1),F(0)],[F(0),F(-1)]]]
def spin(k):
    p = pauli[k+1]
    S = [[F(0)]*4 for _ in range(4)]
    for a in range(1, 3):
        for b in range(1, 3):
            S[a][b] = p[a-1][b-1]
    return [[F(1,2)*S[a][b] for b in range(4)] for a in range(4)]

def to_fock(A):
    # A : (real, imag) 16x16 rational -> complex dict on Fock indices
    Ar, Ai = A
    out = {}
    for s1 in range(4):
        for s2 in range(4):
            for t1 in range(4):
                for t2 in range(4):
                    i = s1 + 4*s2; j = t1 + 4*t2
                    re = Ar[i][j]; im = Ai[i][j] if Ai is not None else F(0)
                    if re != 0 or im != 0:
                        out[(s1,s2,t1,t2)] = (re, im)
    return out

def ceq(A, B):
    # compare two complex dicts
    keys = set(A) | set(B)
    for kk in keys:
        a = A.get(kk, (F(0), F(0)))
        b = B.get(kk, (F(0), F(0)))
        if a != b:
            return False
    return True

def cmulD(A, B):
    out = {}
    for (s1, s2, t1, t2), (r1, im1) in A.items():
        for (s1p, s2p, t1p, t2p), (r2, im2) in B.items():
            if (t1, t2) == (s1p, s2p):
                re = r1*r2 - im1*im2
                im = r1*im2 + im1*r2
                key = (s1, s2, t1p, t2p)
                if key in out:
                    out[key] = (out[key][0]+re, out[key][1]+im)
                else:
                    out[key] = (re, im)
    return {k: v for k, v in out.items() if v != (F(0), F(0))}

print("== toFock (Q 12) == densityDiff? ==")
def dense_to_fock(M16):
    out = {}
    for s1 in range(4):
        for s2 in range(4):
            for t1 in range(4):
                for t2 in range(4):
                    i = s1 + 4*s2; j = t1 + 4*t2
                    v = M16[i][j]
                    if v != 0:
                        out[(s1,s2,t1,t2)] = v
    return out

def caddD(A, B):
    out = dict(A)
    for kk, v in B.items():
        out[kk] = (out.get(kk, (F(0),F(0)))[0] + v[0], out.get(kk, (F(0),F(0)))[1] + v[1])
    return {k: v for k, v in out.items() if v != (F(0),F(0))}

def csubD(A, B):
    out = dict(A)
    for kk, v in B.items():
        out[kk] = (out.get(kk, (F(0),F(0)))[0] - v[0], out.get(kk, (F(0),F(0)))[1] - v[1])
    return {k: v for k, v in out.items() if v != (F(0),F(0))}

numL = dense_to_fock(mkron(I4, number))    # Fock first component = low nibble
numR = dense_to_fock(mkron(number, I4))
densityDiff = csubD({k: (v, F(0)) for k, v in numL.items()}, {k: (v, F(0)) for k, v in numR.items()})
print("Q12 == densityDiff:", ceq(to_fock(QQ(12)), densityDiff))

def obsD(k, diff):
    l = {kk: (v, F(0)) for kk, v in dense_to_fock(mkron(I4, spin(k))).items()}
    r = {kk: (v, F(0)) for kk, v in dense_to_fock(mkron(spin(k), I4)).items()}
    return csubD(l, r) if diff else caddD(l, r)

print("== observables ==")
for k in range(3):
    obsF = obsD(k, False)
    obsT = obsD(k, True)
    halfQ = {kk: (v[0]/2, v[1]/2) for kk, v in to_fock(QQ(k+1)).items()}
    halfQp = {kk: (v[0]/2, v[1]/2) for kk, v in to_fock(QQ(13+k)).items()}
    print("k=%d: (1/2)Q_%d == obs false:" % (k, k+1), ceq(halfQ, obsF),
          " (1/2)Q_%d == obs true:" % (13+k), ceq(halfQp, obsT))
    obsF2 = cmulD(obsF, obsF); obsT2 = cmulD(obsT, obsT)
    fourF = {kk: (4*v[0], 4*v[1]) for kk, v in obsF2.items()}
    fourT = {kk: (4*v[0], 4*v[1]) for kk, v in obsT2.items()}
    qsqF = to_fock(cadd(cmul(QQ(k+1), QQ(k+1)), cmul(QQ(k+1), QQ(k+1))))
    qsqT = to_fock(cadd(cmul(QQ(13+k), QQ(13+k)), cmul(QQ(13+k), QQ(13+k))))
    print("k=%d: Qsq(%d) == 4*(obs false)^2:" % (k, k+1), ceq(qsqF, fourF),
          " Qsq(%d) == 4*(obs true)^2:" % (13+k), ceq(qsqT, fourT))

print("== N^2 / L^2 ==")
totNum = {kk: (v, F(0)) for kk, v in dense_to_fock(total(number)).items()}
qsq0 = to_fock(cadd(cmul(QQ(0), QQ(0)), cmul(QQ(0), QQ(0))))
print("Qsq(0) == (total number)^2:", ceq(qsq0, cmulD(totNum, totNum)))
qsq12 = to_fock(cadd(cmul(QQ(12), QQ(12)), cmul(QQ(12), QQ(12))))
dd2 = cmulD(densityDiff, densityDiff)
print("Qsq(12) == densityDiff^2:", ceq(qsq12, dd2))

print("== bond/current equal-weight ==")
acc = {}
for k in range(3):
    qf = cadd(cmul(QQ(k+1), QQ(k+1)), cmul(QQ(k+1), QQ(k+1)))
    qt = cadd(cmul(QQ(13+k), QQ(13+k)), cmul(QQ(13+k), QQ(13+k)))
    for kk, v in to_fock(qf).items():
        c = acc.get(kk, (F(0),F(0))); acc[kk] = (c[0]+v[0], c[1]+v[1])
    for kk, v in to_fock(qt).items():
        c = acc.get(kk, (F(0),F(0))); acc[kk] = (c[0]-v[0], c[1]-v[1])
bond = {}
for k in range(3):
    pr = cmulD({kk: (v, F(0)) for kk, v in dense_to_fock(mkron(I4, spin(k))).items()},
               {kk: (v, F(0)) for kk, v in dense_to_fock(mkron(spin(k), I4)).items()})
    for kk, v in pr.items():
        c = bond.get(kk, (F(0),F(0))); bond[kk] = (c[0]+v[0], c[1]+v[1])
sixteen = {kk: (16*v[0], 16*v[1]) for kk, v in bond.items()}
acc = {kk: v for kk, v in acc.items() if v != (F(0),F(0))}
print("sum(Qsq minus-sector) - sum(Qsq plus-sector) == 16 * bondSum:", ceq(acc, sixteen))

print("== SSq identity: 4*SSq(k) == Qsq(k+1)/4 - Qsq(13+k)/4 - comm == skip; direct: SSq sparse above ==")

