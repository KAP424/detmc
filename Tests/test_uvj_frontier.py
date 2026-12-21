"""Exact CAR and symmetry regression cases for the analytic frontier report."""
from dataclasses import replace
from fractions import Fraction as F
from itertools import permutations

import pytest

from experiments.uvj_frontier import (
    EDGE, GAP, HOP4, I4, Model, RP, edge, gap, invariant, ordinary, peq,
    R0, times_i, triplet_check, wedge_check,
)
from experiments.uvj_gram import (
    BASIS4, N_OP, padd, pconj, pdag, peye, pkron, pmul, pneg, preal, pscale, psub,
)


@pytest.mark.parametrize('indices', list(permutations((1, 2, 3))))
def test_whole_uvj_seed_rotation(indices):
    assert triplet_check(*indices)


@pytest.mark.parametrize('build,model,shift', [
    (gap, GAP, F(9, 8)), (gap, Model(-1, 1, (0, 0, 0)), F(1, 2)),
    (edge, EDGE, F(-5, 2)), (edge, Model(0, -1, (0, 0, -4)), -1),
    (ordinary, Model(-5, 1, (-2, 4, 6)), F(-1, 2)),
    (ordinary, Model(-2, 0, (-4, 4, 0)), -1),
    (ordinary, Model(0, 0, (0, 0, 0)), 0),
])
def test_car_and_field_signs(build, model, shift):
    w = build(model)
    assert w.shift == shift and w.fields_ok()
    assert peq(w.operator(), model.interaction())
    assert wedge_check(model)
    assert not peq(replace(w, shift=shift+1).operator(), model.interaction())


def test_gap_separation_and_kinetic_endpoints():
    assert GAP.levels() == (F(1, 4), F(1, 4), F(-3, 4), F(7, 4), F(9, 4), F(3, 4))
    assert GAP.kramers_slacks() == (-6, -12)
    w = gap(GAP)
    assert w.margin(4, F(17, 8), -2, 1) == 1
    assert w.margin(3, F(17, 8), -2, 1) == 0
    assert w.margin(2, F(17, 8), -2, 1) < 0
    assert not replace(w, terms=((12, 1),)).fields_ok()  # iL is not real
    assert not replace(w, terms=((0, -1),)).fields_ok()  # real, but not eta-skew
    assert not replace(w, symmetry='P').fields_ok()
    assert not replace(w, symmetry='0').fields_ok()


def test_orthogonal_edges_and_wrong_shift():
    assert EDGE.kramers_slacks() == (-5, -11)
    w = edge(EDGE)
    assert w.margin(F(1, 2), -6, -2, 1) == 1  # empty band
    assert w.margin(F(1, 2), 0, -2, 1) == 1   # full band
    assert w.margin(F(1, 2), -3, -2, 1) < 0
    assert not replace(w, terms=((13, -1),)).fields_ok()
    assert not peq(w.operator(), padd(EDGE.interaction(), pscale(N_OP, F(1, 4))))


def test_ordinary_invariance_and_mixed_rung_compatibility():
    assert invariant(RP, HOP4) and invariant(RP, I4)
    assert invariant(RP, BASIS4[12]) and not invariant(RP, BASIS4[13])
    # T(theta) matches T_P and T_0 on the kinetic term even off the endpoints.
    r = padd(pscale(RP, F(3, 5)), pscale(times_i(R0), F(4, 5)))
    assert invariant(r, HOP4) and peq(pmul(r, pconj(r)), pneg(I4))


def real_det(a):
    """Fraction elimination on the real matrices of the gap example."""
    n = len(a)
    rows = [row[:] for row in a]
    result = F(1)
    for j in range(n):
        pivot = next((k for k in range(j, n) if rows[k][j]), None)
        if pivot is None:
            return F(0)
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            result = -result
        result *= rows[j][j]
        for k in range(j + 1, n):
            f = rows[k][j] / rows[j][j]
            rows[k] = [u - f * v for u, v in zip(rows[k], rows[j])]
    return result


def test_negative_triangle_exact_non_normal_path():
    # beta = log 2. The shifted kinetic is -ones(3) tensor I - 4 I tensor X.
    spatial = padd(peye(3), preal([[F(7, 3)] * 3 for _ in range(3)]))
    transverse = padd(pscale(I4, F(257, 32)), pscale(HOP4, F(255, 32)))
    b = pkron(spatial, transverse)
    eta = pneg(pkron(peye(3), HOP4))
    for site, idx in enumerate((12, 13, 2, 15)):
        # exp(log(2)*M) for M²=I, or exp(i*pi*M/2) = iM.
        m = BASIS4[idx]
        field = times_i(m) if idx == 2 else padd(pscale(I4, F(5, 4)), pscale(m, F(3, 4)))
        proj = preal([[F(i == j == site % 3) for i in range(3)] for j in range(3)])
        g = padd(peye(12), pkron(proj, psub(field, I4)))
        assert peq(pmul(pmul(pdag(g), eta), g), eta)
        b = pmul(g, b)
    assert peq(b, pconj(b)) and not peq(pmul(b, pdag(b)), pmul(pdag(b), b))
    strict = psub(eta, pmul(pmul(pdag(b), eta), b))[0]
    assert all(real_det([row[:k] for row in strict[:k]]) > 0 for k in range(1, 13))
    assert real_det(padd(peye(12), b)[0]) > 0


def test_local_high_temperature_density_slope():
    h = psub(GAP.interaction(), pscale(N_OP, F(17, 8)))
    # N-2 is diagonal. Off-site and interlayer hopping have no diagonal.
    slope = -sum((N_OP[0][i][i] - 2) * h[0][i][i] for i in range(16)) / 16
    assert slope == 1


@pytest.mark.parametrize('build,model', [
    (gap, Model(0, 1, (2, 1, 4))), (gap, Model(1, 0, (2, -1, 1))),
    (edge, Model(0, -1, (3, 0, -3))), (ordinary, Model(-1, 0, (4, 4, 0))),
])
def test_reject_bad_constraints(build, model):
    with pytest.raises(ValueError):
        build(model)
