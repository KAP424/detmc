# Faithful replica of Detmc.UVJGram computable core (D:\lean\detmc)
# Ground-truth tables for UVJGramProducts / UVJGramPhysical work.
from fractions import Fraction as F
import itertools, json

N = 16

def ann(m):
    A = [[F(0)]*N for _ in range(N)]
    for j in range(N):
        if (j >> m) & 1:
            i = j - (1 << m)
            cnt = sum((j >> r) & 1 for r in range(m))
            A[i][j] = F(-1) if cnt % 2 == 1 else F(1)
    return A

ANN = [ann(m) for m in range(4)]

def matmul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(N)) for j in range(N)] for i in range(N)]

def transpose(A):
    return [[A[j][i] for j in range(N)] for i in range(N)]

def bil(i, j):
    return matmul(transpose(ANN[i]), ANN[j])

BIL = [[bil(i, j) for j in range(4)] for i in range(4)]

def eye(n):
    return [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]

# Pauli (order I, X, Y, Z); Y represented as imaginary part matrix Y2i
I2 = eye(2)
X2 = [[F(0), F(1)], [F(1), F(0)]]
Z2 = [[F(1), F(0)], [F(0), F(-1)]]
Y2i = [[F(0), F(-1)], [F(1), F(0)]]

def P2(k):
    # returns (real, imag) 2x2
    if k == 0: return (I2, None)
    if k == 1: return (X2, None)
    if k == 2: return (None, Y2i)
    if k == 3: return (Z2, None)

def kron2(A, B):
    # A, B are (real, imag) pairs of 2x2; index i = 2*d + m ; A on d, B on m
    def g(M, d, m):
        if M is None: return F(0)
        return M[d][m]
    Ar, Ai = A; Br, Bi = B
    R = [[F(0)]*4 for _ in range(4)]
    I = [[F(0)]*4 for _ in range(4)]
    for d in range(2):
        for m in range(2):
            i = 2*d + m
            for d2_ in range(2):
                for m2_ in range(2):
                    j = 2*d2_ + m2_
                    a = (g(Ar, d, d2_), g(Ai, d, d2_))
                    b = (g(Br, m, m2_), g(Bi, m, m2_))
                    # complex multiply a*b
                    rr = a[0]*b[0] - a[1]*b[1]
                    ii = a[0]*b[1] + a[1]*b[0]
                    R[i][j] = rr
                    I[i][j] = ii
    return (R, I)

def cmul(A, B):
    Ar, Ai = A; Br, Bi = B
    if Ar is None: Ar = [[F(0)]*len(A[0] if A[0] else [])]
    n = len(Ar)
    R = [[sum(Ar[i][k]*Br[k][j] - (Ai[i][k] if Ai else F(0))*(Bi[k][j] if Bi else F(0)) for k in range(n)) for j in range(n)] for i in range(n)]
    I = [[sum(Ar[i][k]*(Bi[k][j] if Bi else F(0)) + (Ai[i][k] if Ai else F(0))*Br[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    return (R, I)

def cadd(A, B):
    Ar, Ai = A; Br, Bi = B
    R = [[Ar[i][j] + Br[i][j] for j in range(N)] for i in range(N)] if Ar and Br else None
    I = None
    if (Ai is not None) or (Bi is not None):
        I = [[(Ai[i][j] if Ai else F(0)) + (Bi[i][j] if Bi else F(0)) for j in range(N)] for i in range(N)]
    return (R, I)

def cscale(q, A):
    Ar, Ai = A
    R = [[q*Ar[i][j] for j in range(len(Ar[0]))] for i in range(len(Ar))] if Ar is not None else None
    I = [[q*Ai[i][j] for j in range(len(Ai[0]))] for i in range(len(Ai))] if Ai is not None else None
    return (R, I)

def P4(a, b):
    return kron2(P2(a), P2(b))

def liftM(M):
    # M = (real, imag) 4x4; returns 16x16 (real, imag)
    Mr, Mi = M
    R = [[F(0)]*N for _ in range(N)]
    I = [[F(0)]*N for _ in range(N)]
    for a in range(4):
        for b in range(4):
            if Mr and Mr[a][b] != 0:
                B = BIL[a][b]
                for x in range(N):
                    for y in range(N):
                        R[x][y] += Mr[a][b]*B[x][y]
            if Mi and Mi[a][b] != 0:
                B = BIL[a][b]
                for x in range(N):
                    for y in range(N):
                        I[x][y] += Mi[a][b]*B[x][y]
    R = [[F(0) if v == 0 else v for v in row] for row in R]
    I = [[F(0) if v == 0 else v for v in row] for row in I]
    return (R, I)

QAB = {}
for a in range(4):
    for b in range(4):
        QAB[(a, b)] = liftM(P4(a, b))

def QQ(k):
    return QAB[(k // 4, k % 4)]

numMode = [(BIL[m][m], None) for m in range(4)]
n1 = cadd(numMode[0], numMode[1])
n2 = cadd(numMode[2], numMode[3])
Dq = cadd(cmul(numMode[0], numMode[1]), cmul(numMode[2], numMode[3]))
Mq = cmul(n1, n2)
Nq = liftM((eye(4), None))

p1_2 = [[F(1), F(0)], [F(0), F(0)]]
p2_2 = [[F(0), F(0)], [F(0), F(1)]]

def S1(k):
    return liftM(kron2((p1_2, None), cscale(F(1, 2), P2(k+1))))

def S2(k):
    return liftM(kron2((p2_2, None), cscale(F(1, 2), P2(k+1))))

SSq = [cmul(S1(k), S2(k)) for k in range(3)]

tgtQ = [Nq, Dq, Mq, SSq[0], SSq[1], SSq[2]]

def pairCross(a, b):
    return cadd(cmul(QQ(a), QQ(b)), cmul(QQ(b), QQ(a)))

def innerQ(A, B):
    Ar, Ai = A; Br, Bi = B
    s = F(0)
    for i in range(N):
        for j in range(N):
            s += Ar[i][j]*Br[i][j]
            if Ai is not None and Bi is not None:
                s += Ai[i][j]*Bi[i][j]
    return s

plusLab = [0, 4, 8, 13, 14, 15]
minusLab = [1, 2, 3, 5, 6, 7, 9, 10, 11, 12]

# ---- tables from UVJGramTableDefs / UVJGramData ----
gramM = [[F(80),F(24),F(48),F(0),F(0),F(0)],[F(24),F(10),F(16),F(0),F(0),F(0)],[F(48),F(16),F(36),F(0),F(0),F(0)],[F(0),F(0),F(0),F(1,4),F(0),F(0)],[F(0),F(0),F(0),F(0),F(1,4),F(0)],[F(0),F(0),F(0),F(0),F(0),F(1,4)]]
coeffM = [[F(3,11),F(4,11),F(-7,11),F(4),F(0),F(0)],[F(3,11),F(4,11),F(-7,11),F(0),F(4),F(0)],[F(3,11),F(4,11),F(-7,11),F(0),F(0),F(4)],[F(0),F(0),F(0),F(4),F(4),F(0)],[F(0),F(0),F(0),F(4),F(0),F(4)],[F(0),F(0),F(0),F(0),F(4),F(4)],[F(0),F(2),F(-1),F(4),F(4),F(4)],[F(6,11),F(-14,11),F(-3,11),F(4),F(4),F(4)],[F(6,11),F(30,11),F(-25,11),F(4),F(4),F(4)],[F(12,11),F(-6,11),F(-17,11),F(4),F(4),F(4)],[F(0),F(2),F(-1),F(12),F(4),F(4)],[F(6,11),F(-14,11),F(-3,11),F(12),F(4),F(4)],[F(0),F(2),F(-1),F(4),F(12),F(4)],[F(6,11),F(-14,11),F(-3,11),F(4),F(12),F(4)],[F(0),F(2),F(-1),F(4),F(4),F(12)],[F(6,11),F(-14,11),F(-3,11),F(4),F(4),F(12)]]
tgtDiagP = [[F(-224),F(-32),F(-32),F(-32),F(-32),F(-32)],[F(-76),F(-8),F(-8),F(-4),F(-4),F(-4)],[F(-152),F(-12),F(-12),F(-16),F(-16),F(-16)],[F(0),F(1),F(1),F(2),F(0),F(0)],[F(0),F(1),F(1),F(0),F(2),F(0)],[F(0),F(1),F(1),F(0),F(0),F(2)]]
tgtDiagM = [[F(32),F(32),F(32),F(32),F(32),F(32),F(32),F(32),F(32),F(32)],[F(4),F(4),F(4),F(8),F(8),F(8),F(8),F(8),F(8),F(12)],[F(16),F(16),F(16),F(12),F(12),F(12),F(12),F(12),F(12),F(8)],[F(2),F(0),F(0),F(-1),F(1),F(1),F(-1),F(1),F(1),F(0)],[F(0),F(2),F(0),F(1),F(-1),F(1),F(1),F(-1),F(1),F(0)],[F(0),F(0),F(2),F(1),F(1),F(-1),F(1),F(1),F(-1),F(0)]]

def testQ(f):
    acc = ( [[F(0)]*N for _ in range(N)], None )
    for b in range(6):
        acc = cadd(acc, cscale(coeffM[f][b], tgtQ[b]))
    return acc

wPM = [[sum(coeffM[f][b]*tgtDiagP[b][i] for b in range(6)) for i in range(6)] for f in range(16)]
wMM = [[sum(coeffM[f][b]*tgtDiagM[b][j] for b in range(6)) for j in range(10)] for f in range(16)]

if __name__ == "__main__":
    # 1) gram sanity: innerQ(tgtQ a, tgtQ b) == gramM
    ok = True
    for a in range(6):
        for b in range(6):
            v = innerQ(tgtQ[a], tgtQ[b])
            if v != gramM[a][b]:
                ok = False
                print("GRAM MISMATCH", a, b, v, gramM[a][b])
    print("gramM ok:", ok)

    # 2) wP/wM factors: innerQ(testQ f, pairCross(p_i,p_i)) == -2 wPM f i ; minus +2 wMM
    # (cached: pairCross and testQ are precomputed once)
    PC = {}
    def pc(a, b):
        if (a, b) not in PC:
            PC[(a, b)] = pairCross(a, b)
        return PC[(a, b)]
    TQ = [testQ(f) for f in range(16)]
    okP = okM = True
    for f in range(16):
        for i in range(6):
            v = innerQ(TQ[f], pc(plusLab[i], plusLab[i]))
            if v != -2*wPM[f][i]:
                okP = False; print("wP mismatch", f, i, v, -2*wPM[f][i])
        for j in range(10):
            v = innerQ(TQ[f], pc(minusLab[j], minusLab[j]))
            if v != 2*wMM[f][j]:
                okM = False; print("wM mismatch", f, j, v, 2*wMM[f][j])
    print("wP half-factor ok:", okP, " wM:", okM)

    # 3) off-diagonal zeros (60 pairs x 16 f)
    bad = 0
    for f in range(16):
        for i in range(6):
            for j in range(i+1, 6):
                v = innerQ(TQ[f], pc(plusLab[i], plusLab[j]))
                if v != 0: bad += 1; print("plus offdiag nonzero", f, i, j, v)
        for i in range(10):
            for j in range(i+1, 10):
                v = innerQ(TQ[f], pc(minusLab[i], minusLab[j]))
                if v != 0: bad += 1; print("minus offdiag nonzero", f, i, j, v)
    print("offdiag zeros bad:", bad)

    # 4) T1: tgtQ vs diagonal squares (6 x 16)
    T1 = [[innerQ(tgtQ[b], pc(k, k)) for k in range(16)] for b in range(6)]
    print("T1 (rows = tgtQ b, cols = k):")
    for b in range(6):
        print(" b=%d:" % b, [str(x) for x in T1[b]])

    # 5) T2: tgtQ vs same-parity off-diagonal pairCross (should be 0?)
    bad2 = 0
    for b in range(6):
        for i in range(6):
            for j in range(i+1, 6):
                v = innerQ(tgtQ[b], pc(plusLab[i], plusLab[j]))
                if v != 0: bad2 += 1; print("  tgt-plus nonzero b=%d i=%d j=%d: %s" % (b, i, j, v))
        for i in range(10):
            for j in range(i+1, 10):
                v = innerQ(tgtQ[b], pc(minusLab[i], minusLab[j]))
                if v != 0: bad2 += 1; print("  tgt-minus nonzero b=%d i=%d j=%d: %s" % (b, i, j, v))
    print("tgtQ-level offdiag nonzeros:", bad2)

    # 6) mixed-parity pairings: innerQ(tgtQ b, pairCross(k,l)) for k in plus, l in minus
    Tmix = {}
    for b in range(6):
        for i in range(6):
            for j in range(10):
                Tmix[(b, plusLab[i], minusLab[j])] = innerQ(tgtQ[b], pc(plusLab[i], minusLab[j]))
    nz = sum(1 for v in Tmix.values() if v != 0)
    print("mixed-parity nonzero pairings:", nz, "of", len(Tmix))
    for key, v in sorted(Tmix.items()):
        if v != 0:
            print("  b=%d k=%d l=%d -> %s" % (key[0], key[1], key[2], v))
