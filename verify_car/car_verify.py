# -*- coding: utf-8 -*-
"""Independent CAR verification for the two-layer U-V-XYZ density-channel
programme (team detmc-uvj, member explorer).

Self-contained: everything is rebuilt from the CAR anticommutation relations
only; the team package `signfree` is NOT imported, so this is a genuinely
independent cross-check.  Structural identities are verified in EXACT rational
arithmetic (Fraction real/imag pairs): PASS/FAIL carries no floating point
tolerance.  Randomized HS path checks are seeded (seed=17).

Sections
  C0  CAR relations and Kramers structures R R* = -I
  C1  frozen-interface calibrations (density point, U=7/4 point), exact 16x16
  C2  per-class Kramers admissibility of every channel field (table)
  C3  t8 isotropic candidate -1/2 (Qx^2+Qy^2) = -N+M+4 S1.S2,
      combined point (U,V,J,t_perp)=(1,1,16/3,1/2), lambda=3/2, controls
  C4  t8 anisotropic candidates 1/2 (Q_{x,k}^2+Q_{y,k}^2)-N
      = -M + 4 sum_{i!=k} S1i S2i - 4 S1k S2k for k=x,y,z,
      combined point (1,-1,(-8/3,16/3,16/3),1/2), lambda=-1/2, class scan
  C5  eight-channel region: exact per-class feasibility (closed form),
      cross-validation of the frozen formula
      dJ>=0 (each axis), V<=0, 4|U| <= sum_d J - 4V,
      negative examples (1,1,16/3) and (1,-1,(-8/3,16/3,16/3))
  C6  HS decoupling: 24-point Gauss-Hermite moment identities and seeded
      random-path trace-vs-det with det >= 0 (reproduction, not proof)
  C7  library of the 16 diagonal squares (tau_a x sigma_b)^2 and which of
      them are clean (U,V,J)-ray generators (exact residuals)
  C8  Pauli twirl numerics for the mixed-Gram conjecture (evidence only)
  C9  restricted ray family (singlet pair h>=0, triplet pairs r_i>=0):
      float LP prescreen + exact vertex confirmation vs the captain's
      closed-form projection criterion
      m>=4V, two smallest J sum>=0, 4|U|<=s-4V-8b, and the suggested
      sufficiency recipe (h=V if V>0; r=-m/4 on the most negative axis if
      m<0; else zero).  Treated strictly as a falsifiable hand-calculated
      projection, never as an upper bound for Gram or other methods.

Run:  python verify_car\\car_verify.py    (writes verify_car\\results.json)
"""
from fractions import Fraction as F
import itertools
import json
import os
import numpy as np
from scipy.linalg import expm
from scipy.optimize import linprog
from scipy.special import roots_hermitenorm

SEED = 17
TOL = 1e-9

# --------------------------------------------------------------------------
# exact complex matrices stored as (Re, Im) pairs of Fraction matrices
# --------------------------------------------------------------------------

def zmat(n, m=None):
    m = n if m is None else m
    return [[F(0) for _ in range(m)] for _ in range(n)]


def preal(A):
    return (A, zmat(len(A), len(A[0])))


def peye(n):
    return ([[F(1) if i == j else F(0) for j in range(n)] for i in range(n)],
            zmat(n))


def padd(A, B):
    ar, ai = A; br, bi = B
    n, m = len(ar), len(ar[0])
    return ([[ar[i][j] + br[i][j] for j in range(m)] for i in range(n)],
            [[ai[i][j] + bi[i][j] for j in range(m)] for i in range(n)])


def pneg(A):
    ar, ai = A
    return ([[-x for x in row] for row in ar], [[-x for x in row] for row in ai])


def psub(A, B):
    return padd(A, pneg(B))


def pscale(A, s):
    ar, ai = A
    return ([[s * x for x in row] for row in ar], [[s * x for x in row] for row in ai])


def pmul(A, B):
    ar, ai = A; br, bi = B
    n, m, p = len(ar), len(br), len(br[0])
    cr = [[sum(ar[i][k] * br[k][j] - ai[i][k] * bi[k][j] for k in range(m))
           for j in range(p)] for i in range(n)]
    ci = [[sum(ar[i][k] * bi[k][j] + ai[i][k] * br[k][j] for k in range(m))
           for j in range(p)] for i in range(n)]
    return (cr, ci)


def pkron(A, B):
    (ar, ai), (br, bi) = A, B
    na, ma = len(ar), len(ar[0]); nb, mb = len(br), len(br[0])
    n, m = na * nb, ma * mb
    cr = [[F(0)] * m for _ in range(n)]
    ci = [[F(0)] * m for _ in range(n)]
    for i in range(na):
        for j in range(ma):
            a, b = ar[i][j], ai[i][j]
            for p in range(nb):
                for q in range(mb):
                    cr[i * nb + p][j * mb + q] = a * br[p][q] - b * bi[p][q]
                    ci[i * nb + p][j * mb + q] = a * bi[p][q] + b * br[p][q]
    return (cr, ci)


def pdag(A):
    """Conjugate transpose of an exact pair."""
    ar, ai = A
    n, m = len(ar), len(ar[0])
    return ([[ar[j][i] for j in range(m)] for i in range(n)],
            [[-ai[j][i] for j in range(m)] for i in range(n)])


def pconj(A):
    ar, ai = A
    return (ar, [[-x for x in row] for row in ai])


def peq(A, B):
    ar, ai = A; br, bi = B
    for i in range(len(ar)):
        for j in range(len(ar[0])):
            if ar[i][j] != br[i][j] or ai[i][j] != bi[i][j]:
                return False
    return True


def pmaxabs(A):
    ar, ai = A
    return max(max(abs(float(x)) for x in row) for row in ar + ai)


def p2np(A):
    ar, ai = A
    return np.array([[complex(float(ar[i][j]), float(ai[i][j]))
                      for j in range(len(ar[0]))] for i in range(len(ar))],
                     dtype=complex)


# --------------------------------------------------------------------------
# one-particle 2x2 blocks (tau = layer Pauli, sigma = spin Pauli)
# --------------------------------------------------------------------------

def s0(): return peye(2)
def sx(): return preal([[F(0), F(1)], [F(1), F(0)]])
def sy(): return (zmat(2), [[F(0), F(-1)], [F(1), F(0)]])           # sigma_y
def sz(): return preal([[F(1), F(0)], [F(0), F(-1)]])
def p1(): return preal([[F(1), F(0)], [F(0), F(0)]])
def p2(): return preal([[F(0), F(0)], [F(0), F(1)]])
def eps(): return preal([[F(0), F(1)], [F(-1), F(0)]])              # i*sigma_y

SPIN = [sx(), sy(), sz()]

# --------------------------------------------------------------------------
# Fock space (16 dim) built purely from CAR
# --------------------------------------------------------------------------

def annihilator(mode):
    n = 16
    rows = [[F(0)] * n for _ in range(n)]
    bit = 1 << mode
    for ket in range(n):
        if ket & bit:
            parity = bin(ket & (bit - 1)).count('1') % 2
            rows[ket ^ bit][ket] = F(-1 if parity else 1)
    return rows


CANN = [annihilator(i) for i in range(4)]
CPAI = [[[CANN[i][j][k] for j in range(16)] for k in range(16)] for i in range(4)]
BIL = [[pmul(preal(CPAI[i]), preal(CANN[j])) for j in range(4)] for i in range(4)]


def lift(M):
    """Second quantization of a 4x4 one-particle matrix: sum M_ij c_i^d c_j."""
    mr, mi = M
    acc_r, acc_i = zmat(16), zmat(16)
    for i in range(4):
        for j in range(4):
            if mr[i][j] == 0 and mi[i][j] == 0:
                continue
            br, _ = BIL[i][j]          # bilinears are real matrices
            rar, rai = mr[i][j], mi[i][j]
            for a in range(16):
                row_r, row_i, brow = acc_r[a], acc_i[a], br[a]
                for b in range(16):
                    v = brow[b]
                    if v:
                        row_r[b] += rar * v
                        row_i[b] += rai * v
    return (acc_r, acc_i)


# mode layout: mode = 2*layer + spin (kron first factor = layer)
HOP4 = pkron(sx(), s0())                   # tau_x \otimes I : interlayer hop
NF4 = peye(4)                              # identity one-particle matrix
LF4 = pkron(sz(), s0())                    # tau_z \otimes I : layer imbalance
SIG4 = [pkron(s0(), pscale(SPIN[k], F(1, 2))) for k in range(3)]
DEL4 = [pkron(sz(), pscale(SPIN[k], F(1, 2))) for k in range(3)]
QX4 = pkron(sx(), s0())                    # tau_x \otimes I  (bond)
QY4 = pkron(sy(), s0())                    # tau_y \otimes I  (current)
QXK = [pkron(sx(), SPIN[k]) for k in range(3)]
QYK = [pkron(sy(), SPIN[k]) for k in range(3)]

# many-body operators
N_OP = lift(NF4)
n_mode = [BIL[k][k] for k in range(4)]
n1 = padd(n_mode[0], n_mode[1])
n2 = padd(n_mode[2], n_mode[3])
M_OP = pmul(n1, n2)                        # interlayer density product n1*n2
D_OP = padd(pmul(n_mode[0], n_mode[1]), pmul(n_mode[2], n_mode[3]))
L_OP = psub(n1, n2)
S1 = [lift(pkron(p1(), pscale(SPIN[k], F(1, 2)))) for k in range(3)]
S2 = [lift(pkron(p2(), pscale(SPIN[k], F(1, 2)))) for k in range(3)]
SS = [pmul(S1[k], S2[k]) for k in range(3)]

CLASSES = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
CLASS_NAME = {(1, 1, 1): 'class0', (1, -1, -1): 'class1',
              (-1, 1, -1): 'class2', (-1, -1, 1): 'class3'}


def R_of(d):
    e = eps()
    if d == (1, 1, 1):
        return pkron(sx(), e)
    if d == (1, -1, -1):
        return pkron(e, sz())
    if d == (-1, 1, -1):
        return pkron(e, s0())
    if d == (-1, -1, 1):
        return pkron(e, sx())
    raise ValueError(d)


def kramers_rel(R, M):
    """'comm' iff R M* == M R ; 'anticomm' iff R M* == -M R ; else None."""
    rmp = pmul(R, pconj(M))
    mr = pmul(M, R)
    if peq(rmp, mr):
        return 'comm'
    if peq(rmp, pneg(mr)):
        return 'anticomm'
    return None


def square_ok(R, M, g):
    """May a square with coefficient g on lift(M)^2 carry an HS field obeying
    R (aM)* = (aM) R ?  alpha^2 = -2 dt g: g<0 -> real field (RM*=MR),
    g>0 -> imaginary field (RM*=-MR); g=0 always fine."""
    if g == 0:
        return True
    rel = kramers_rel(R, M)
    return rel == ('comm' if g < 0 else 'anticomm')


# --------------------------------------------------------------------------
# Hamiltonians
# --------------------------------------------------------------------------

def h_phys(t, U, V, j):
    H = pscale(lift(HOP4), -t)
    if U:
        H = padd(H, pscale(D_OP, U))
    if V:
        H = padd(H, pscale(M_OP, V))
    for k in range(3):
        if j[k]:
            H = padd(H, pscale(SS[k], j[k]))
    return H


def h_chan(t, lam, squares):
    """One-body -t*hop + lam*N  plus  sum g * lift(M)^2."""
    H = padd(pscale(lift(HOP4), -t), pscale(N_OP, lam))
    for g, M in squares:
        L = lift(M)
        H = padd(H, pscale(pmul(L, L), g))
    return H


# --------------------------------------------------------------------------
# C0
# --------------------------------------------------------------------------

def check_car():
    zero16 = (zmat(16), zmat(16))
    ok = True
    for i in range(4):
        for j in range(4):
            anti = padd(pmul(preal(CANN[i]), preal(CANN[j])),
                        pmul(preal(CANN[j]), preal(CANN[i])))
            if not peq(anti, zero16):
                ok = False
            can = padd(pmul(preal(CANN[i]), preal(CPAI[j])),
                       pmul(preal(CPAI[j]), preal(CANN[i])))
            want = preal([[F(1) if (i == j and k == l) else F(0)
                           for l in range(16)] for k in range(16)])
            if not peq(can, want):
                ok = False
    minusI4 = pneg(peye(4))
    kram = all(peq(pmul(R_of(d), pconj(R_of(d))), minusI4) for d in CLASSES)
    # sentinel: number operators nonzero and idempotent
    idem = all(BIL[k][k] != zmat(16) and
               peq(pmul(BIL[k][k], BIL[k][k]), BIL[k][k]) for k in range(4))
    # occupation anchors (requested by captain): n1*n2 = 0 on |up,0>, = 4 on
    # |up down, up down>; plus N, D, L^2 and S.S diagonal anchors.
    SS_sum = padd(padd(SS[0], SS[1]), SS[2])
    L2 = pmul(L_OP, L_OP)
    spec = [
        ('N|up,0>', N_OP, 1, F(1)),
        ('M|up,0>', M_OP, 1, F(0)),
        ('N|ud,0>', N_OP, 3, F(2)),
        ('M|ud,0>', M_OP, 3, F(0)),
        ('D|ud,0>', D_OP, 3, F(1)),
        ('N|u,u>', N_OP, 5, F(2)),
        ('M|u,u>', M_OP, 5, F(1)),
        ('SSsum|u,u>', SS_sum, 5, F(1, 4)),
        ('M|u,d>', M_OP, 6, F(1)),
        ('SSsum|u,d>', SS_sum, 6, F(-1, 4)),
        ('N|ud,ud>', N_OP, 15, F(4)),
        ('M|ud,ud>', M_OP, 15, F(4)),
        ('D|ud,ud>', D_OP, 15, F(2)),
        ('L2|ud,ud>', L2, 15, F(0)),
        ('L2|ud,0>', L2, 3, F(4)),
        ('SSsum|ud,ud>', SS_sum, 15, F(0)),
    ]
    anchors = {}
    anchors_ok = True
    for nam, O, idx, want in spec:
        rv, iv = O[0][idx][idx], O[1][idx][idx]
        good = (rv == want and iv == 0)
        anchors[nam] = {'value': str(rv), 'want': str(want), 'ok': good}
        anchors_ok = anchors_ok and good
    return {'car_relations': ok, 'kramers_RRstar_minusI': kram,
            'number_ops_idempotent': idem,
            'occupation_anchors': anchors, 'anchors_ok': anchors_ok}


# --------------------------------------------------------------------------
# C1 calibrations
# --------------------------------------------------------------------------

def check_calibrations():
    out = {}
    t = F(1, 3)
    sq = [(F(-1, 4), NF4), (F(1, 4), LF4)]
    Hc = h_chan(t, F(0), sq)
    Hp = h_phys(t, F(0), F(-1), (F(0), F(0), F(0)))
    out['density_point_exact'] = peq(Hc, Hp)
    out['density_point_residual'] = pmaxabs(psub(Hc, Hp))
    lhs = padd(pscale(pmul(N_OP, N_OP), F(-1, 4)),
               pscale(pmul(L_OP, L_OP), F(1, 4)))
    out['density_square_identity_N2L2_4M'] = peq(lhs, pscale(M_OP, F(-1)))
    t = F(1, 2)
    sq = [(F(-1, 2), DEL4[k]) for k in range(3)] + [(F(1, 2), LF4)]
    Hc = h_chan(t, F(-1, 8), sq)
    Hp = h_phys(t, F(7, 4), F(-1), (F(1), F(1), F(1)))
    out['u74_point_exact'] = peq(Hc, Hp)
    out['u74_point_residual'] = pmaxabs(psub(Hc, Hp))
    return out


# --------------------------------------------------------------------------
# C2 admissibility table
# --------------------------------------------------------------------------

CHAN_NAMES = [('Sig_x', SIG4[0]), ('Sig_y', SIG4[1]), ('Sig_z', SIG4[2]),
              ('Del_x', DEL4[0]), ('Del_y', DEL4[1]), ('Del_z', DEL4[2]),
              ('N_field', NF4), ('L_field', LF4),
              ('Qx_bond', QX4), ('Qy_current', QY4), ('Hop', HOP4),
              ('Qx_sigx', QXK[0]), ('Qx_sigy', QXK[1]), ('Qx_sigz', QXK[2]),
              ('Qy_sigx', QYK[0]), ('Qy_sigy', QYK[1]), ('Qy_sigz', QYK[2])]
CHAN_LOOKUP = dict(CHAN_NAMES)


def admissibility_table():
    table = {}
    for d in CLASSES:
        R = R_of(d)
        row = {}
        for nam, M in CHAN_NAMES:
            rel = kramers_rel(R, M)
            row[nam] = rel
        table[CLASS_NAME[d]] = row
    return table


def class_admits(d, spec):
    """spec: list of (channel name, coefficient g)."""
    R = R_of(d)
    return all(square_ok(R, CHAN_LOOKUP[nam], g) for nam, g in spec)


# --------------------------------------------------------------------------
# C3 t8 isotropic candidate
# --------------------------------------------------------------------------

ISO_SPEC = [('Del_x', F(-2, 3)), ('Del_y', F(-2, 3)), ('Del_z', F(-2, 3)),
            ('Qx_bond', F(-1, 2)), ('Qy_current', F(-1, 2)), ('Hop', F(-1, 2))]
ISO_SQUARES = [(F(-2, 3), DEL4[k]) for k in range(3)] + \
              [(F(-1, 2), QX4), (F(-1, 2), QY4)]


def check_t8_iso():
    out = {}
    lhs = pscale(padd(pmul(lift(QX4), lift(QX4)), pmul(lift(QY4), lift(QY4))),
                 F(-1, 2))
    rhs = padd(pscale(N_OP, F(-1)),
               padd(M_OP, pscale(padd(padd(SS[0], SS[1]), SS[2]), F(4))))
    out['identity_exact'] = peq(lhs, rhs)
    out['identity_residual'] = pmaxabs(psub(lhs, rhs))
    out['fields_admissible_class0'] = class_admits((1, 1, 1), ISO_SPEC)
    Hc = h_chan(F(1, 2), F(3, 2), ISO_SQUARES)
    Hp = h_phys(F(1, 2), F(1), F(1), (F(16, 3),) * 3)
    out['combined_exact'] = peq(Hc, Hp)
    out['combined_residual'] = pmaxabs(psub(Hc, Hp))
    for lam, tag in ((F(11, 8), 'minus_1/8'), (F(13, 8), 'plus_1/8')):
        out['lambda_control_' + tag + '_breaks'] = not peq(
            h_chan(F(1, 2), lam, ISO_SQUARES), Hp)
    out['class_scan'] = {CLASS_NAME[d]: class_admits(d, ISO_SPEC)
                         for d in CLASSES}
    return out


# --------------------------------------------------------------------------
# C4 t8 anisotropic (XYZ) candidates
# --------------------------------------------------------------------------

XYZ_SPEC = [('Del_x', F(-2, 3)), ('Del_y', F(-2, 3)), ('Del_z', F(-2, 3)),
            ('Qx_sigx', F(1, 2)), ('Qy_sigx', F(1, 2)), ('Hop', F(-1, 2))]
XYZ_SQUARES = [(F(-2, 3), DEL4[k]) for k in range(3)] + \
              [(F(1, 2), QXK[0]), (F(1, 2), QYK[0])]


def check_t8_xyz():
    out = {}
    ident = {}
    for k in range(3):
        lhs = psub(pscale(padd(pmul(lift(QXK[k]), lift(QXK[k])),
                               pmul(lift(QYK[k]), lift(QYK[k]))), F(1, 2)), N_OP)
        rhs = padd(pscale(M_OP, F(-1)),
                   pscale(padd(padd(SS[0], SS[1]), SS[2]), F(4)))
        rhs = padd(rhs, pscale(SS[k], F(-8)))
        ident['xyz'[k]] = {'exact': peq(lhs, rhs),
                           'residual': pmaxabs(psub(lhs, rhs))}
    out['identity'] = ident
    out['class_scan_kx'] = {CLASS_NAME[d]: class_admits(d, XYZ_SPEC)
                            for d in CLASSES}
    Hc = h_chan(F(1, 2), F(-1, 2), XYZ_SQUARES)
    Hp = h_phys(F(1, 2), F(1), F(-1), (F(4, 3) - F(4), F(4, 3) + F(4),
                                       F(4, 3) + F(4)))
    out['combined_kx_exact_class0'] = peq(Hc, Hp)
    out['combined_kx_residual'] = pmaxabs(psub(Hc, Hp))
    for lam, tag in ((F(-3, 8), 'plus_1/8'), (F(-5, 8), 'minus_1/8')):
        out['lambda_control_' + tag + '_breaks'] = not peq(
            h_chan(F(1, 2), lam, XYZ_SQUARES), Hp)
    # per-axis combined constructions for k=y and k=z (identity level)
    for k in (1, 2):
        sq = [(F(-2, 3), DEL4[q]) for q in range(3)] + \
             [(F(1, 2), QXK[k]), (F(1, 2), QYK[k])]
        J = [F(4, 3) + F(4), F(4, 3) - F(4), F(4, 3) + F(4)]
        if k == 2:
            J = [F(4, 3) + F(4), F(4, 3) + F(4), F(4, 3) - F(4)]
        Hc = h_chan(F(1, 2), F(-1, 2), sq)
        Hp = h_phys(F(1, 2), F(1), F(-1), tuple(J))
        out['combined_k' + 'xyz'[k] + '_exact'] = peq(Hc, Hp)
        out['class_scan_k' + 'xyz'[k]] = {
            CLASS_NAME[d]: class_admits(
                d, [('Del_x', F(-2, 3)), ('Del_y', F(-2, 3)), ('Del_z', F(-2, 3)),
                    ('Qx_sig' + 'xyz'[k], F(1, 2)),
                    ('Qy_sig' + 'xyz'[k], F(1, 2)), ('Hop', F(-1, 2))])
            for d in CLASSES}
    return out


# --------------------------------------------------------------------------
# C5 eight-channel exact feasibility (closed form) and region formula
# --------------------------------------------------------------------------

def spin_delta_boxes(R, j):
    """Per axis the exact interval of delta = a - b, given numbers j and the
    class R.  Returns list of (lo, hi) Fractions or None-for-infinite, or the
    string 'forbidden' if a spin channel cannot appear at all."""
    out = []
    for k in range(3):
        relS = kramers_rel(R, SIG4[k])
        relD = kramers_rel(R, DEL4[k])
        ups, los = [], []
        if relS == 'comm':          # a <= 0 -> delta <= -j/2
            ups.append(-j[k] / 2)
        elif relS == 'anticomm':    # a >= 0 -> delta >= -j/2
            los.append(-j[k] / 2)
        else:                       # Sigma channel forbidden -> a = 0
            ups.append(-j[k] / 2); los.append(-j[k] / 2)
        if relD == 'comm':          # -b <= 0 -> b >= 0 -> delta <= +j/2
            ups.append(j[k] / 2)
        elif relD == 'anticomm':    # b <= 0 -> delta >= +j/2
            los.append(j[k] / 2)
        else:                       # Delta channel forbidden -> b = 0
            ups.append(j[k] / 2); los.append(j[k] / 2)
        lo = None
        for x in los:
            lo = x if lo is None else max(lo, x)
        hi = None
        for x in ups:
            hi = x if hi is None else min(hi, x)
        if lo is not None and hi is not None and lo > hi:
            return 'infeasible-boxes'
        out.append((lo, hi))
    return out


def eight_channel_feasible(d, U, V, j):
    """Exact closed-form feasibility of the eight-channel decomposition for
    class d.  Returns (True/False/None, note)."""
    if V > 0:
        return False, 'V>0'
    R = R_of(d)
    boxes = spin_delta_boxes(R, j)
    if boxes == 'infeasible-boxes':
        return False, 'per-axis delta box empty'
    relL = kramers_rel(R, LF4)
    if relL == 'anticomm':
        e_hi = -V / 2
    else:                            # 'comm' or forbidden: E pinned to 0
        e_hi = F(0)
    slo, shi = F(0), F(0)
    unb_lo = unb_hi = False
    for lo, hi in boxes:
        if lo is None:
            unb_lo = True
        else:
            slo += lo
        if hi is None:
            unb_hi = True
        else:
            shi += hi
    t0 = -2 * U + 2 * V
    t1 = -2 * U + 2 * V + 8 * e_hi
    t_lo, t_hi = min(t0, t1), max(t0, t1)
    ok_up = unb_hi or slo <= t_hi
    ok_dn = unb_lo or shi >= t_lo
    return (ok_up and ok_dn), {'sum_delta': (None if unb_lo else str(slo),
                                             None if unb_hi else str(shi)),
                'target_range': (str(t_lo), str(t_hi))}


def region_formula(d, U, V, j):
    if V > 0:
        return False
    if any(d[k] * j[k] < 0 for k in range(3)):
        return False
    return 4 * abs(U) <= sum(d[k] * j[k] for k in range(3)) - 4 * V


def check_region():
    out = {'per_class_agreement': {}, 'mismatches': [], 'negative_examples': {}}
    Us = [F(-2), F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(2)]
    Vs = [F(-2), F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(2)]
    rng = np.random.default_rng(123)
    pool = [F(-2), F(-3, 2), F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(3, 2), F(2)]
    jtrips = [tuple(map(F, d)) for d in CLASSES]
    while len(jtrips) < 14:
        j = tuple(pool[i] for i in rng.integers(0, len(pool), size=3))
        if j not in jtrips:
            jtrips.append(j)
    for d in CLASSES:
        agree = total = skipped = positives = 0
        for U in Us:
            for V in Vs:
                for j in jtrips:
                    lp, note = eight_channel_feasible(d, U, V, j)
                    if lp is None:
                        skipped += 1
                        continue
                    total += 1
                    positives += int(lp)
                    fm = region_formula(d, U, V, j)
                    if lp == fm:
                        agree += 1
                    elif len(out['mismatches']) < 12:
                        out['mismatches'].append(
                            {'class': CLASS_NAME[d], 'U': str(U), 'V': str(V),
                             'J': [str(x) for x in j], 'lp': lp, 'formula': fm})
        out['per_class_agreement'][CLASS_NAME[d]] = {
            'agree': agree, 'compared': total, 'skipped': skipped, 'positive': positives}
    out['negative_examples'] = {
        'iso_1_1_16o3_outside_all_classes': all(
            eight_channel_feasible(d, F(1), F(1), (F(16, 3),) * 3)[0] is False
            for d in CLASSES),
        'xyz_1_m1_outside_all_classes': all(
            eight_channel_feasible(d, F(1), F(-1),
                                   (F(-8, 3), F(16, 3), F(16, 3)))[0] is False
            for d in CLASSES)}
    out['control_J5_superposition_family'] = {
        CLASS_NAME[d]: eight_channel_feasible(d, F(1), F(0), (F(1),) * 3)[0]
        for d in CLASSES}
    return out


# --------------------------------------------------------------------------
# C6 HS decoupling numerics
# --------------------------------------------------------------------------

def exp_factor(h):
    vals, vecs = np.linalg.eigh(h)
    return lambda z: (vecs * np.exp(z * vals)) @ vecs.conj().T


def hs_check(name, k0_pair, squares, seed=SEED, samples=64, slices=4, dt=0.125):
    nodes, weights = roots_hermitenorm(24)
    rep = {'name': name, 'gh_max_residual': 0.0, 'trace_det_max_residual': 0.0,
           'min_real_det': float('inf'), 'negative_det_count': 0,
           'seed': seed, 'samples': samples, 'slices': slices, 'dt': dt}
    k0 = p2np(k0_pair)
    fields = []
    for g, M in squares:
        alpha = np.sqrt(complex(-2 * dt * float(g)))
        L = p2np(lift(M))
        one, many = exp_factor(p2np(M)), exp_factor(L)
        m4 = sum(w * one(alpha * s) for w, s in zip(weights, nodes)) / np.sqrt(2 * np.pi)
        m16 = sum(w * many(alpha * s) for w, s in zip(weights, nodes)) / np.sqrt(2 * np.pi)
        t4 = expm(-dt * float(g) * (p2np(M) @ p2np(M)))
        t16 = expm(-dt * float(g) * (L @ L))
        rep['gh_max_residual'] = max(
            rep['gh_max_residual'],
            np.linalg.norm(m4 - t4) / max(1., np.linalg.norm(t4)),
            np.linalg.norm(m16 - t16) / max(1., np.linalg.norm(t16)))
        fields.append((alpha, one, many))
    rng = np.random.default_rng(seed)
    e1, e16 = expm(-dt * k0), expm(-dt * p2np(lift(k0_pair)))
    for _ in range(samples):
        prod, fock = np.eye(4), np.eye(16)
        for _ in range(slices):
            prod = prod @ e1
            fock = fock @ e16
            for alpha, one, many in fields:
                x = rng.standard_normal()
                prod = prod @ one(alpha * x)
                fock = fock @ many(alpha * x)
        det = np.linalg.det(np.eye(4) + prod)
        tr = np.trace(fock)
        rep['trace_det_max_residual'] = max(
            rep['trace_det_max_residual'], abs(det - tr) / max(1., abs(tr)))
        rep['min_real_det'] = min(rep['min_real_det'], float(det.real))
        if det.real < -1e-10:
            rep['negative_det_count'] += 1
    return rep


def check_hs():
    out = []
    out.append(hs_check('calib_density_U0_Vm1_J0',
                        padd(pscale(HOP4, F(-1, 3)), pscale(NF4, F(0))),
                        [(F(-1, 4), NF4), (F(1, 4), LF4)]))
    out.append(hs_check('calib_U74_Vm1_J1',
                        padd(pscale(HOP4, F(-1, 2)), pscale(NF4, F(-1, 8))),
                        [(F(-1, 2), DEL4[k]) for k in range(3)] +
                        [(F(1, 2), LF4)]))
    out.append(hs_check('t8_iso_combined_U1_V1_J16o3',
                        padd(pscale(HOP4, F(-1, 2)), pscale(NF4, F(3, 2))),
                        ISO_SQUARES))
    out.append(hs_check('t8_xyz_combined_U1_Vm1',
                        padd(pscale(HOP4, F(-1, 2)), pscale(NF4, F(-1, 2))),
                        XYZ_SQUARES))
    return out


# --------------------------------------------------------------------------
# C7 library of the 16 diagonal squares
# --------------------------------------------------------------------------

def _exact_solve(columns, y):
    n, m = len(y), len(columns)
    A = [[columns[k][i] for k in range(m)] + [y[i]] for i in range(n)]
    row = 0
    piv = []
    for col in range(m):
        pr = None
        for r in range(row, n):
            if A[r][col] != 0:
                pr = r
                break
        if pr is None:
            continue
        A[row], A[pr] = A[pr], A[row]
        inv = F(1) / A[row][col]
        A[row] = [x * inv for x in A[row]]
        for r in range(n):
            if r != row and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [a - fac * b for a, b in zip(A[r], A[row])]
        piv.append(col)
        row += 1
        if row == n:
            break
    for r in range(row, n):
        if A[r][m] != 0:
            return None, False
    coeffs = [F(0)] * m
    for idx, col in enumerate(piv):
        coeffs[col] = A[idx][m]
    return coeffs, True


def check_library():
    taus = [s0(), sx(), sy(), sz()]
    basis = [peye(16), N_OP, M_OP, D_OP, n1, n2, SS[0], SS[1], SS[2]]
    cols = []
    for B in basis:
        r, i = B
        cols.append([x for row in r for x in row])
    lib = {}
    for a in range(4):
        for b in range(4):
            M = pkron(taus[a], SPIN[b - 1] if b else s0())
            O = pmul(lift(M), lift(M))
            r, i = O
            y = [x for row in r for x in row]
            imag_flat = [x for row in i for x in row]
            coeffs, ok = _exact_solve(cols, y)
            ok = ok and all(x == 0 for x in imag_flat)
            key = 'tau%s|sig%s' % ('0xyz'[a], '0xyz'[b])
            if ok and coeffs is not None:
                lib[key] = {'clean': True, 'U': str(coeffs[3]), 'V': str(coeffs[2]),
                            'J': [str(coeffs[6]), str(coeffs[7]), str(coeffs[8])],
                            'N': str(coeffs[1]), 'n1': str(coeffs[4]),
                            'n2': str(coeffs[5])}
            else:
                lib[key] = {'clean': False}
    return lib


# --------------------------------------------------------------------------
# C8 Pauli twirl (conjecture support only)
# --------------------------------------------------------------------------

def _conjugate_hphys(P, t, U, V, j):
    """Conjugate the rung Hamiltonian by the Pauli string P at the bilinear
    level: Gamma^dag B(M) Gamma = B(P M P^dag) for the fermionic implementer
    Gamma, and the action extends through products of bilinears (homomorphism).
    This bypasses lift(P), which is NOT the fermionic implementer."""
    def LX(X):
        return lift(pmul(pmul(P, X), pdag(P)))
    nn = []
    for k in range(4):
        Ek = zmat(4)
        Ek[k][k] = F(1)
        nn.append(LX(preal(Ek)))
    s1 = [LX(pkron(p1(), pscale(SPIN[k], F(1, 2)))) for k in range(3)]
    s2 = [LX(pkron(p2(), pscale(SPIN[k], F(1, 2)))) for k in range(3)]
    H = pscale(LX(HOP4), -t)
    H = padd(H, pscale(padd(pmul(nn[0], nn[1]), pmul(nn[2], nn[3])), U))
    H = padd(H, pscale(pmul(padd(nn[0], nn[1]), padd(nn[2], nn[3])), V))
    for k in range(3):
        H = padd(H, pscale(pmul(s1[k], s2[k]), j[k]))
    return H


def _twirl_hphys(t, U, V, j):
    acc = None
    taus = [s0(), sx(), sy(), sz()]
    for a in range(4):
        for b in range(4):
            Hc = _conjugate_hphys(pkron(taus[a], SPIN[b - 1] if b else s0()),
                                  t, U, V, j)
            acc = Hc if acc is None else padd(acc, Hc)
    return pscale(acc, F(1, 16))


def check_twirl():
    out = {}
    out['isotropic_interaction_invariant'] = peq(
        _twirl_hphys(F(0), F(1), F(1), (F(16, 3),) * 3),
        h_phys(F(0), F(1), F(1), (F(16, 3),) * 3))
    out['isotropic_residual'] = pmaxabs(psub(
        _twirl_hphys(F(0), F(1), F(1), (F(16, 3),) * 3),
        h_phys(F(0), F(1), F(1), (F(16, 3),) * 3)))
    out['anisotropic_interaction_invariant'] = peq(
        _twirl_hphys(F(0), F(1), F(1), (F(4), F(2), F(0))),
        h_phys(F(0), F(1), F(1), (F(4), F(2), F(0))))
    # tau_z conjugation flips the interlayer hop at the bilinear level
    Pz = pkron(sz(), s0())
    flipped = lift(pmul(pmul(Pz, HOP4), pdag(Pz)))
    out['tau_z_flips_hopping'] = peq(flipped, pscale(lift(HOP4), F(-1)))
    out['note'] = ('Conjecture support only: the twirled interaction stays '
                   'equal to the target iff the target is twirl-invariant; '
                   'PSD preservation of a twirled Gram form is immediate from '
                   'convexity, but the passage from a twirled interaction to '
                   'an admissible Kramers-class decomposition is NOT proven '
                   'here.')
    return out


# --------------------------------------------------------------------------
# C9 restricted ray family vs the captain's projection criterion
# --------------------------------------------------------------------------

# LP variables: x = (delta1, delta2, delta3, h, r1, r2, r3, C, E)  (9 vars)
NV = 9
ID_D = (0, 1, 2)
ID_H, ID_R = 3, (4, 5, 6)
ID_C, ID_E = 7, 8


def ray_criterion(U, V, J):
    s = sum(J)
    m = min(J)
    b = max(F(0), V, -m / 4)
    js = sorted(J)
    c1 = m >= 4 * V
    c2 = js[0] + js[1] >= 0
    c3 = 4 * abs(U) <= s - 4 * V - 8 * b
    return c1 and c2 and c3, (c1, c2, c3)


def ray_recipe(U, V, J):
    """The captain's suggested sufficiency recipe.  Returns (h, r tuple) or
    None if the recipe does not apply."""
    m = min(J)
    h = V if V > 0 else F(0)
    r = [F(0)] * 3
    if m < 0:
        k = J.index(m)
        r[k] = -m / 4
    return h, tuple(r)


def build_extended_rows(d, U, V, J, reading):
    """Exact LP rows for the extended family.  Returns (ineqs, eqs, lo_bnd,
    hi_bnd) where ineqs/eqs are (coeff list, rhs) meaning coeffs.x + rhs <= 0
    (resp. == 0); bounds are per-variable Fractions or None."""
    R = R_of(d)
    ineqs, eqs = [], []
    lo = [None] * NV
    hi = [None] * NV
    for i in ID_D:
        lo[i] = hi[i] = None          # delta free
    for i in (ID_H,) + ID_R + (ID_C, ID_E):
        lo[i] = F(0); hi[i] = None
    # pair-channel Kramers pins
    if not (square_ok(R, QX4, F(-1)) and square_ok(R, QY4, F(-1))):
        hi[ID_H] = F(0)               # h = 0
    for k in range(3):
        if not (square_ok(R, QXK[k], F(1)) and square_ok(R, QYK[k], F(1))):
            hi[ID_R[k]] = F(0)        # r_k = 0
    if reading == 'R1':
        hi[ID_C] = F(0); hi[ID_E] = F(0)
    elif reading == 'R3':
        hi[ID_C] = F(0)
    # equation V = -2(C+E) + h - R
    c = [F(0)] * NV
    c[ID_C] = F(-2); c[ID_E] = F(-2); c[ID_H] = F(1)
    for k in range(3):
        c[ID_R[k]] = F(-1)
    eqs.append((c, -V))
    # equation sum(delta) = -2U - 4C + 4E   ->  sum(delta) + 4C - 4E + 2U = 0
    c = [F(0)] * NV
    for i in ID_D:
        c[i] = F(1)
    c[ID_C] = F(4); c[ID_E] = F(-4)
    eqs.append((c, 2 * U))
    # per-axis box edges: j'_k = J_k - 4h - 4R + 8 r_k
    for k in range(3):
        relS = kramers_rel(R, SIG4[k])
        relD = kramers_rel(R, DEL4[k])

        def jform(k=k):
            c = [F(0)] * NV
            c[ID_H] = F(-4)
            for q in range(3):
                c[ID_R[q]] = F(-4)
            c[ID_R[k]] = F(4)
            return c, J[k]

        def edge(k, fac, upper):
            """upper: delta_k <= fac*j'_k ; lower: delta_k >= fac*j'_k.
            Returns (coeffs, rhs) meaning coeffs.x + rhs <= 0."""
            cf, Jk = jform(k)
            row = [F(0)] * NV
            if upper:
                row[ID_D[k]] = F(1)
                for i in range(NV):
                    row[i] -= fac * cf[i]
                return row, -fac * Jk
            row[ID_D[k]] = F(-1)
            for i in range(NV):
                row[i] += fac * cf[i]
            return row, fac * Jk

        if relS == 'comm':            # delta_k <= -j'_k/2
            ineqs.append(edge(k, F(-1, 2), True))
        elif relS == 'anticomm':      # delta_k >= -j'_k/2
            ineqs.append(edge(k, F(-1, 2), False))
        else:                         # a_k pinned to 0: delta_k = -j'_k/2
            eqs.append(edge(k, F(-1, 2), True))
        if relD == 'comm':            # delta_k <= +j'_k/2
            ineqs.append(edge(k, F(1, 2), True))
        elif relD == 'anticomm':      # delta_k >= +j'_k/2
            ineqs.append(edge(k, F(1, 2), False))
        else:                         # b_k pinned to 0: delta_k = +j'_k/2
            eqs.append(edge(k, F(1, 2), True))
    return ineqs, eqs, lo, hi


def _rows_to_float(ineqs, eqs, lo, hi):
    A_ub = []; b_ub = []
    for cf, rhs in ineqs:
        A_ub.append([float(x) for x in cf]); b_ub.append(-float(rhs))
    for cf, rhs in eqs:
        A_ub.append([float(x) for x in cf]); b_ub.append(-float(rhs))
        A_ub.append([-float(x) for x in cf]); b_ub.append(float(rhs))
    bounds = []
    for i in range(NV):
        l = None if lo[i] is None else float(lo[i])
        h = None if hi[i] is None else float(hi[i])
        bounds.append((l, h))
    return A_ub, b_ub, bounds


def lp_feasible_float(d, U, V, J, reading):
    ineqs, eqs, lo, hi = build_extended_rows(d, U, V, J, reading)
    A_ub, b_ub, bounds = _rows_to_float(ineqs, eqs, lo, hi)
    res = linprog(np.zeros(NV), A_ub=np.array(A_ub), b_ub=np.array(b_ub),
                  bounds=bounds, method='highs')
    if res.status not in (0, 2):
        raise RuntimeError('C9: unresolved LP: ' + res.message)
    return res.status == 0, (res.x if res.status == 0 else None)


def _eval_row(cf, rhs, x):
    return sum(cf[i] * x[i] for i in range(NV)) + rhs


def _exact_rank(rows):
    """Exact rank of the coefficient parts of (coeffs, rhs) rows."""
    M = [list(r[0]) for r in rows]
    if not M:
        return 0
    ncols = len(M[0])
    rank = 0
    r0 = 0
    for col in range(ncols):
        pr = None
        for r in range(r0, len(M)):
            if M[r][col] != 0:
                pr = r
                break
        if pr is None:
            continue
        M[r0], M[pr] = M[pr], M[r0]
        inv = F(1) / M[r0][col]
        M[r0] = [v * inv for v in M[r0]]
        for r in range(len(M)):
            if r != r0 and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [a - fac * b for a, b in zip(M[r], M[r0])]
        rank += 1
        r0 += 1
        if r0 == len(M):
            break
    return rank


def lp_feasible_exact(d, U, V, J, reading, max_combos=None):
    """Return (True, witness), (False, None) after exhaustive enumeration,
    or (None, None) on truncation. The polyhedron is pointed: h, r, C, E
    are bounded below and each delta is bounded once these are fixed."""
    U, V, J = F(U), F(V), tuple(map(F, J))
    ineqs, eqs, lo, hi = build_extended_rows(d, U, V, J, reading)
    pool = list(ineqs)
    for i in range(NV):
        if lo[i] is not None:
            row = [F(0)] * NV; row[i] = F(-1)
            if lo[i] == hi[i]:
                eqs.append((row, lo[i]))
                continue
            pool.append((row, lo[i]))          # -x_i + lo_i <= 0
        if hi[i] is not None:
            row = [F(0)] * NV; row[i] = F(1)
            pool.append((row, -hi[i]))         # x_i - hi_i <= 0
    need = max(0, NV - _exact_rank(eqs))
    for attempt, combo in enumerate(itertools.combinations(range(len(pool)), need)):
        if max_combos is not None and attempt >= max_combos:
            return None, None
        rows = [pool[i] for i in combo] + eqs
        if len(rows) < NV:
            continue
        # Rows store c.x + rhs = 0, hence the augmented column must be -rhs.
        A = [list(cf) + [-rhs] for cf, rhs in rows]
        m = len(A)
        x = None
        # Gaussian elimination
        M = [row[:] for row in A]
        piv_cols = []
        r0 = 0
        for col in range(NV):
            pr = None
            for r in range(r0, m):
                if M[r][col] != 0:
                    pr = r
                    break
            if pr is None:
                continue
            M[r0], M[pr] = M[pr], M[r0]
            inv = F(1) / M[r0][col]
            M[r0] = [v * inv for v in M[r0]]
            for r in range(m):
                if r != r0 and M[r][col] != 0:
                    fac = M[r][col]
                    M[r] = [a - fac * b for a, b in zip(M[r], M[r0])]
            piv_cols.append(col)
            r0 += 1
            if r0 == NV:
                break
        if r0 < NV:
            continue
        bad = False
        for r in range(r0, m):
            if M[r][NV] != 0:
                bad = True
                break
        if bad:
            continue
        x = [F(0)] * NV
        for idx, col in enumerate(piv_cols):
            x[col] = M[idx][NV]
        ok = all(_eval_row(cf, rhs, x) <= 0 for cf, rhs in ineqs)
        if ok:
            ok = all(_eval_row(cf, rhs, x) == 0 for cf, rhs in eqs)
        if ok:
            ok = all(lo[i] <= x[i] for i in range(NV) if lo[i] is not None)
        if ok:
            ok = all(x[i] <= hi[i] for i in range(NV) if hi[i] is not None)
        if ok:
            return True, x
    return False, None


def witness_from_x(d, U, V, J, x, reading='R2'):
    """Turn an LP solution into channel parameters and verify the FULL
    channel Hamiltonian equals the physical one, exactly."""
    delta = [x[i] for i in ID_D]
    h, r = x[ID_H], [x[i] for i in ID_R]
    C, E = x[ID_C], x[ID_E]
    R = R_of(d)
    sq = []
    for k in range(3):
        a_k = (J[k] - 4 * h - 4 * sum(r) + 8 * r[k]) / 4 + delta[k] / 2
        b_k = (J[k] - 4 * h - 4 * sum(r) + 8 * r[k]) / 4 - delta[k] / 2
        if a_k:
            sq.append((a_k, SIG4[k]))
        if -b_k:
            sq.append((-b_k, DEL4[k]))
    if C:
        sq.append((-C, NF4))
    if E:
        sq.append((E, LF4))
    if h:
        sq.append((-h / 2, QX4)); sq.append((-h / 2, QY4))
    for k in range(3):
        if r[k]:
            sq.append((r[k] / 2, QXK[k])); sq.append((r[k] / 2, QYK[k]))
    lam = U / 2 + 2 * (C - E) + h - sum(r)
    Hc = h_chan(F(0), lam, sq)
    Hp = h_phys(F(0), U, V, J)
    return peq(Hc, Hp) and all(square_ok(R, m, g) for g, m in sq), lam, sq


def check_ray_family():
    out = {'benchmarks': {}, 'grid_agreement': {}, 'mismatches': [],
           'exact_confirmations': 0, 'exact_refutations': 0}
    bench = [
        ('iso_1_1_16o3', F(1), F(1), (F(16, 3),) * 3),
        ('xyz_1_m1', F(1), F(-1), (F(-8, 3), F(16, 3), F(16, 3))),
        ('teeth_1_1_4', F(1), F(1), (F(4),) * 3),
    ]
    # hand-built exact witnesses (same decompositions as C3/C4): x =
    # (delta1, delta2, delta3, h, r1, r2, r3, C, E); six-square witness
    # a=0, b=2/3 per axis (delta = -2/3).
    hand = {
        'iso_1_1_16o3': ((1, 1, 1), [F(-2, 3)] * 3, F(1), [F(0)] * 3,
                         F(0), F(0)),
        'xyz_1_m1': ((1, 1, 1), [F(-2, 3)] * 3, F(0),
                     [F(1), F(0), F(0)], F(0), F(0)),
    }

    def rows_exact_ok(d, U, V, J, x):
        ineqs, eqs, lo, hi = build_extended_rows(d, U, V, J, 'R2')
        ok = all(_eval_row(cf, rhs, x) <= 0 for cf, rhs in ineqs)
        ok = ok and all(_eval_row(cf, rhs, x) == 0 for cf, rhs in eqs)
        ok = ok and all(lo[i] <= x[i] for i in range(NV) if lo[i] is not None)
        ok = ok and all(x[i] <= hi[i] for i in range(NV) if hi[i] is not None)
        return ok

    for name, U, V, J in bench:
        crit, parts = ray_criterion(U, V, J)
        row = {'criterion': crit, 'conditions': [bool(p) for p in parts]}
        ex = {}
        for d in CLASSES:
            hand_w = hand.get(name)
            if hand_w is not None and d == hand_w[0]:
                _tag, delta, h_h, h_r, h_C, h_E = hand_w
                x = list(delta) + [h_h] + list(h_r) + [h_C, h_E]
                rows_ok = rows_exact_ok(d, U, V, J, x)
                wok, _lam, _sq = witness_from_x(d, U, V, J, x)
                ex[CLASS_NAME[d]] = {'feasible': True, 'rows_exact': rows_ok,
                                     'witness_verified': wok}
                if rows_ok and wok:
                    out['exact_confirmations'] += 1
                if not (rows_ok and wok):
                    raise AssertionError(('invalid manual witness', name, d))
            else:
                fok, _ = lp_feasible_float(d, U, V, J, 'R2')
                ok, x = lp_feasible_exact(d, U, V, J, 'R2')
                if ok is None or fok != ok:
                    raise AssertionError(('benchmark unresolved or inconsistent', name, d))
                if ok:
                    if not witness_from_x(d, U, V, J, x)[0]:
                        raise AssertionError(('invalid recovered witness', name, d))
                    out['exact_confirmations'] += 1
                else:
                    out['exact_refutations'] += 1
                ex[CLASS_NAME[d]] = {'feasible': ok, 'confirmed_exact': True}
        row['exact_R2'] = ex
        # recipe check
        rr = ray_recipe(U, V, J)
        if rr is not None:
            h, r = rr
            Rp = sum(r)
            Vp = V - h + Rp
            Jp = tuple(J[k] - 4 * h - 4 * Rp + 8 * r[k] for k in range(3))
            feas = {}
            for d in CLASSES:
                ok, _ = eight_channel_feasible(d, U, Vp, Jp)
                feas[CLASS_NAME[d]] = ok
            # also verify the recipe channel operator identity exactly
            sq = []
            if h:
                sq += [(F(-1) * h / 2, QX4), (F(-1) * h / 2, QY4)]
            for k in range(3):
                if r[k]:
                    sq += [(r[k] / 2, QXK[k]), (r[k] / 2, QYK[k])]
            lam_pairs = h - sum(r)
            Hpairs = h_chan(F(0), lam_pairs, sq)
            Hwant = h_phys(F(0), F(0), V - Vp,
                           tuple(J[k] - Jp[k] for k in range(3)))
            row['recipe'] = {'h': str(h), 'r': [str(v) for v in r],
                             'residual_V': str(Vp),
                             'residual_J': [str(v) for v in Jp],
                             'pairs_operator_exact': peq(Hpairs, Hwant),
                             'residual_eight_square': dict(feas)}
        out['benchmarks'][name] = row
    # R2 class0 is the only family to which the projection criterion applies.
    # R1 (C=E=0) and the cross-class union are descriptive controls only.
    Us = [F(-1), F(-1, 2), F(0), F(1, 2), F(1)]
    Vs = [F(-1), F(-1, 2), F(0), F(1, 2), F(1)]
    rng = np.random.default_rng(45)
    pool = [F(-2), F(-3, 2), F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(3, 2), F(2)]
    jtrips = [tuple(map(F, d)) for d in CLASSES] + [(F(0),)*3, (F(2),)*3]
    while len(jtrips) < 10:
        j = tuple(pool[i] for i in rng.integers(0, len(pool), size=3))
        if j not in jtrips:
            jtrips.append(j)
    for reading in ('R1', 'R2'):
        total = positive0 = positive_union = agree0 = 0
        for U in Us:
            for V in Vs:
                for J in jtrips:
                    crit, _ = ray_criterion(U, V, J)
                    cells = [lp_feasible_float(d, U, V, J, reading)[0] for d in CLASSES]
                    ok0 = cells[0]
                    total += 1
                    positive0 += int(ok0)
                    positive_union += int(any(cells))
                    if reading != 'R2':
                        continue
                    if crit == ok0:
                        agree0 += 1
                    elif len(out['mismatches']) < 10:
                        out['mismatches'].append({'U': str(U), 'V': str(V),
                            'J': list(map(str, J)), 'criterion': crit, 'float_class0': ok0})
        out['grid_agreement'][reading] = {
            'rows': total, 'class0_positive': positive0, 'union_positive': positive_union,
            'criterion_agree_class0': agree0 if reading == 'R2' else None}
    return out


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------

def main():
    results = {}
    print('== C0 CAR / Kramers structures ==')
    results['C0'] = check_car()
    print(results['C0'])

    print('== C1 frozen-interface calibrations ==')
    results['C1'] = check_calibrations()
    print(results['C1'])

    print('== C2 Kramers admissibility table (comm / anticomm / None) ==')
    results['C2'] = admissibility_table()
    for d, row in results['C2'].items():
        print(' ', d)
        for nam, rel in row.items():
            print('   %-12s %s' % (nam, rel))

    print('== C3 t8 isotropic candidate ==')
    results['C3'] = check_t8_iso()
    for k, v in results['C3'].items():
        print(' ', k, '=', v)

    print('== C4 t8 anisotropic candidates ==')
    results['C4'] = check_t8_xyz()
    for k, v in results['C4'].items():
        print(' ', k, '=', v)

    print('== C5 eight-channel region ==')
    results['C5'] = check_region()
    print(' agreement:', results['C5']['per_class_agreement'])
    print(' mismatches:', results['C5']['mismatches'])
    print(' negative examples:', results['C5']['negative_examples'])
    print(' control J5:', results['C5']['control_J5_superposition_family'])

    print('== C6 HS decoupling (seed %d) ==' % SEED)
    results['C6'] = check_hs()
    for r in results['C6']:
        print(' %-28s gh=%.2e trace_det=%.2e min_det=%.4f neg=%d' %
              (r['name'], r['gh_max_residual'], r['trace_det_max_residual'],
               r['min_real_det'], r['negative_det_count']))

    print('== C7 diagonal-square library ==')
    results['C7'] = check_library()
    for key, v in results['C7'].items():
        if v.get('clean'):
            print('  %-12s U=%s V=%s J=%s  (N=%s n1=%s n2=%s)' %
                  (key, v['U'], v['V'], v['J'], v['N'], v['n1'], v['n2']))
        else:
            print('  %-12s not clean' % key)

    print('== C8 Pauli twirl (conjecture support) ==')
    results['C8'] = check_twirl()
    for k, v in results['C8'].items():
        print(' ', k, '=', v)

    print('== C9 restricted ray family vs projection criterion ==')
    results['C9'] = check_ray_family()
    for k, v in results['C9']['benchmarks'].items():
        print(' ', k, json.dumps(v, default=str))
    print(' grid:', results['C9']['grid_agreement'])
    print(' mismatches:', results['C9']['mismatches'])
    print(' exact confirmations:', results['C9']['exact_confirmations'],
          ' exact refutations:', results['C9']['exact_refutations'])

    ok_flags = {
        'C0_car': results['C0']['car_relations'] and results['C0']['kramers_RRstar_minusI'],
        'C0_anchors': results['C0']['anchors_ok'],
        'C5_grid': not results['C5']['mismatches'] and all(
            0 < v['positive'] < v['compared'] for v in results['C5']['per_class_agreement'].values()),
        'C9_grid': not results['C9']['mismatches'] and
                   0 < results['C9']['grid_agreement']['R2']['class0_positive'] < 250,
        'C1_density': results['C1']['density_point_exact'],
        'C1_u74': results['C1']['u74_point_exact'],
        'C3_identity': results['C3']['identity_exact'],
        'C3_combined': results['C3']['combined_exact'],
        'C4_identity_kx': results['C4']['identity']['x']['exact'],
        'C4_combined_kx': results['C4']['combined_kx_exact_class0'],
        'C5_neg_iso': results['C5']['negative_examples']['iso_1_1_16o3_outside_all_classes'],
        'C5_neg_xyz': results['C5']['negative_examples']['xyz_1_m1_outside_all_classes'],
        'C6_clean': all(r['gh_max_residual'] < TOL and
                        r['trace_det_max_residual'] < TOL and
                        r['negative_det_count'] == 0 for r in results['C6']),
    }
    print('SUMMARY:', json.dumps(ok_flags))
    if not all(ok_flags.values()):
        raise AssertionError(ok_flags)
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, 'results.json'), 'w', encoding='utf-8') as fh:
        json.dump(results, fh, default=str, indent=1, ensure_ascii=False)
    print('results written to verify_car/results.json')
    return results


if __name__ == '__main__':
    main()
