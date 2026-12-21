"""Fraction-exact regression for the class0 joint full-matrix LP (t14).

Pins the captain-verified mixed identity at (U,V,J,t)=(1,-1,(4,4,4),1/2):
16(H_int + N/2) = 6 O12^2 - 6 O15^2 + 5(O1+O2)^2 + (O5+O6)^2 + (O9+O10)^2
- 3(O13-O14)^2 with O_i = lift(BASIS4[i]) and lambda = -1/2, plus the honest
interpretation: every pair cross operator is nonzero, the weighted cross sum
vanishes, and a clean diagonal alternative reproduces the same target.
"""

from fractions import Fraction as F
from pathlib import Path
import sys

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from experiments.uvj_gram import (BASIS4, D_OP, M_OP, N_OP, SS, T_PERP,  # noqa: E402
                                  build_joint_columns, joint_exact_check,
                                  joint_lp_solve, kramers_rel, lift, padd,
                                  peq, pmul, pscale, R_of, zmat)

TGT = (F(1), F(-1), (F(4), F(4), F(4)))
TT = T_PERP[(1, 1, 1)]
ZERO = (zmat(16), zmat(16))


def h_int(target):
    U, V, J = target
    H = pscale(D_OP, U)
    H = padd(H, pscale(M_OP, V))
    for k in range(3):
        H = padd(H, pscale(SS[k], J[k]))
    return H


def pair_square(ia, ib, sign=1):
    v = padd(pscale(BASIS4[ia], F(1)), pscale(BASIS4[ib], F(sign)))
    return pmul(lift(v), lift(v))


def single_square(i):
    L = lift(BASIS4[i])
    return pmul(L, L)


def cross(ia, ib):
    La, Lb = lift(BASIS4[ia]), lift(BASIS4[ib])
    return padd(pmul(La, Lb), pmul(Lb, La))


def test_regression_identity_exact():
    lhs = pscale(padd(h_int(TGT), pscale(N_OP, F(1, 2))), F(16))
    rhs = padd(padd(pscale(single_square(12), F(6)),
                    pscale(single_square(15), F(-6))),
               padd(padd(pscale(pair_square(1, 2), F(5)),
                         pair_square(5, 6)),
                    padd(pair_square(9, 10),
                         pscale(pair_square(13, 14, -1), F(-3)))))
    assert peq(lhs, rhs)


def test_cross_operators_nonzero_but_weighted_sum_zero():
    pairs = ((1, 2), (5, 6), (9, 10), (13, 14))
    for ia, ib in pairs:
        assert not peq(cross(ia, ib), ZERO), 'cross (%d,%d) unexpectedly zero' % (ia, ib)
    total = padd(padd(pscale(cross(1, 2), F(5)), pscale(cross(5, 6), F(1))),
                 padd(pscale(cross(9, 10), F(1)), pscale(cross(13, 14), F(3))))
    assert peq(total, ZERO)


def test_field_parities_match():
    R_rel = lambda M: kramers_rel(R_of((1, 1, 1)), M)
    assert R_rel(BASIS4[12]) == 'anticomm'
    assert R_rel(BASIS4[15]) == 'comm'
    assert R_rel(padd(BASIS4[1], BASIS4[2])) == 'anticomm'
    assert R_rel(padd(BASIS4[5], BASIS4[6])) == 'anticomm'
    assert R_rel(padd(BASIS4[9], BASIS4[10])) == 'anticomm'
    assert R_rel(padd(pscale(BASIS4[13], F(1)), pscale(BASIS4[14], F(-1)))) == 'comm'


def test_joint_columns_no_prescreening():
    from experiments.uvj_gram import float_span_residual, entry_operator, exact_span_coeffs
    cols, rel, n_pairs = build_joint_columns((1, 1, 1))
    assert n_pairs == 60 and len(cols) == 136  # 16 singles + 120 pair columns
    names = {c['name'] for c in cols}
    assert {'s12:tauz|sig0', 's15:tauz|sigz', 'p+(1,2)', 'p-(1,2)',
            'p-(13,14)'} <= names
    # a residual-carrying single (tau x|sig0) must NOT be screened out
    assert float_span_residual(entry_operator([BASIS4[4]])) > 1e-9
    assert 's4:taux|sig0' in names
    # Do not lose the 24 columns whose only out-of-span component is imaginary.
    residuals = [exact_span_coeffs(c['mat']) is None for c in cols]
    assert sum(residuals) == 128
    assert [float_span_residual(c['mat']) > 1e-9 for c in cols] == residuals


MIXED = {'s12:tauz|sig0': F(3, 8), 's15:tauz|sigz': F(3, 8),
         'p+(1,2)': F(5, 16), 'p+(5,6)': F(1, 16), 'p+(9,10)': F(1, 16),
         'p-(13,14)': F(3, 16)}
DIAGONAL = {'s1:tau0|sigx': F(5, 16), 's2:tau0|sigy': F(5, 16),
            's5:taux|sigx': F(1, 16), 's6:taux|sigy': F(1, 16),
            's9:tauy|sigx': F(1, 16), 's10:tauy|sigy': F(1, 16),
            's12:tauz|sig0': F(3, 8), 's13:tauz|sigx': F(3, 16),
            's14:tauz|sigy': F(3, 16), 's15:tauz|sigz': F(3, 8)}


def test_joint_exact_known_weights_lambda_minus_half():
    cols, rel, _ = build_joint_columns((1, 1, 1))
    known = set(MIXED) | set(DIAGONAL)
    assert known <= {c['name'] for c in cols}
    ok, mu = joint_exact_check(cols, [MIXED.get(c['name'], F(0)) for c in cols],
                               F(-1, 2), TGT, TT, (1, 1, 1))
    assert ok and mu == F(-1, 2)
    ok_d, mu_d = joint_exact_check(cols, [DIAGONAL.get(c['name'], F(0)) for c in cols],
                                   F(-1, 2), TGT, TT, (1, 1, 1))
    assert ok_d and mu_d == F(-1, 2)
    # negative weights are rejected, and the wrong shift is rejected
    bad = [MIXED.get(c['name'], F(0)) for c in cols]
    k = [i for i, c in enumerate(cols) if c['name'] == 's12:tauz|sig0'][0]
    bad[k] = -bad[k]
    assert joint_exact_check(cols, bad, F(-1, 2), TGT, TT, (1, 1, 1))[0] is False
    assert joint_exact_check(cols, [MIXED.get(c['name'], F(0)) for c in cols],
                             F(1, 2), TGT, TT, (1, 1, 1))[0] is False


def test_joint_lp_regression_point_and_controls():
    status, x, meta = joint_lp_solve((1, 1, 1), TGT, mix_objective=True)
    assert status == 'feasible'
    names = meta['names']
    assert x[names.index('p+(1,2)')] - x[names.index('p-(1,2)')] > 0
    # negative control: teeth stay outside the joint LP as well
    assert joint_lp_solve((1, 1, 1), (F(1), F(1), (F(4),) * 3))[0] == 'infeasible'
    # positive control: the WZ boundary point stays feasible
    assert joint_lp_solve((1, 1, 1), (F(1), F(1), (F(16, 3),) * 3))[0] == 'feasible'
