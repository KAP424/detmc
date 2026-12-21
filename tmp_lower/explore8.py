"""Explore v8: certificate W supported on the 2-particle sector block.

The channel generators (squares and same-sector anticommutators of bilinears)
are number-conserving, hence block-diagonal in the particle-number sectors.
On the 2-particle sector (6-dim), each generator has a 6x6 block.  Look for a
Hermitian W2 (6x6) orthogonal (Frobenius) to all 76 generator blocks with
<W2, target2> != 0 at a RayCond point.  Such W2 refutes the no-shift identity
by a purely linear argument (no PSD needed).
"""
import sys, os
import numpy as np
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.uvj_psd import (PLUS0, MINUS0, pair_op)
from experiments.uvj_gram import BASIS4, D_OP, M_OP, SS, N_OP, lift, padd, pmul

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


PVAR = [(ia, ib) for ia in range(6) for ib in range(ia, 6)]
MVAR = [(ia, ib) for ia in range(10) for ib in range(ia, 10)]


def gen_op(sector, ia, ib):
    sign = -1 if sector == "p" else 1
    lst = PLUS0 if sector == "p" else MINUS0
    j, k = lst[ia], lst[ib]
    if ia == ib:
        return pair_op(j, j, sign)
    return scaleop(pair_op(j, k, sign), F(2))


GEN = [gen_op("p", ia, ib) for (ia, ib) in PVAR] + \
      [gen_op("m", ia, ib) for (ia, ib) in MVAR]

# 2-particle sector basis: pairs (a<b) of modes; order: (0,1),(0,2),(0,3),(1,2),(1,3),(2,3)
pairs = [(a, b) for a in range(4) for b in range(a + 1, 4)]
pidx = {p: i for i, p in enumerate(pairs)}


def block2(op):
    """6x6 complex block of op on the 2-particle sector (as np array)."""
    B = np.zeros((6, 6), dtype=complex)
    for a in range(4):
        for b in range(a + 1, 4):
            i = pidx[(a, b)]
            for c in range(4):
                for d in range(c + 1, 4):
                    j = pidx[(c, d)]
                    B[i, j] = complex(op[0][a + b * 4 - 0][c + d * 4] if False else 0)
    return B


# build the 2-particle block from matrix entries: row index = a + 4*b? Need the
# occupation-bit convention: |state> indexed by s in 0..15 with bits = occupied modes.
def state_index(modes):
    s = 0
    for m in modes:
        s += 1 << m
    return s


two_states = [(a, b) for a in range(4) for b in range(a + 1, 4)]
sidx = {st: state_index(st) for st in two_states}


def block2(op):
    B = np.zeros((6, 6), dtype=complex)
    for i, st_i in enumerate(two_states):
        for j, st_j in enumerate(two_states):
            si, sj = sidx[st_i], sidx[st_j]
            B[i, j] = complex(op[0][si][sj], op[1][si][sj])
    return B


def herm_vec(B):
    """Real vectorization of a Hermitian 6x6: diagonal reals + off-diag (re, im)."""
    v = []
    for i in range(6):
        v.append(B[i, i].real)
        assert abs(B[i, i].imag) < 1e-12
    for i in range(6):
        for j in range(i + 1, 6):
            v.append(B[i, j].real)
            v.append(B[i, j].imag)
    return np.array(v)


G2 = [herm_vec(block2(g)) for g in GEN]
A2 = np.array(G2)  # 76 x 42
print("2-block generator matrix rank:", np.linalg.matrix_rank(A2))
u, s, vt = np.linalg.svd(A2)
ns = vt[np.sum(s > 1e-9):]  # null space basis (rows)
print("null space dim:", ns.shape[0])

U0, V0, J0 = 1.0, 1.0, (6.0, 6.0, 6.0)
T2 = herm_vec(block2(h_int(U0, V0, J0)))
proj = ns @ T2
print("<W2, target2> over null space basis:", np.round(proj, 6))
nz = np.nonzero(np.abs(proj) > 1e-8)[0]
print("nonzero directions:", len(nz))

# Build a sparse rational certificate: take the null-space vector with max |proj|,
# then sparsify by rounding small entries to 0 and re-checking orthogonality.
if len(nz) > 0:
    kbest = nz[np.argmax(np.abs(proj))]
    w = ns[kbest]
    print("best W2 (rounded 1e-6):")
    wr = np.round(w * 1e6).astype(int)
    print(wr)
    # check orthogonality of the rounded vector
    resid = A2 @ wr
    print("max |A2 w|:", np.abs(resid).max())
    print("<W2, target2>:", float(wr @ T2))
