"""Exact enumeration must distinguish a cutoff from exhaustion."""

from fractions import Fraction as F

import pytest

from verify_car import car_verify as car


@pytest.mark.parametrize('v,j', [(1, F(16, 3)), (-1, 0), (-1, 1)])
def test_exact_vertices_recover_feasible_models(v, j):
    args = ((1, 1, 1), F(1), F(v), (F(j),) * 3)
    ok, x = car.lp_feasible_exact(*args, 'R2')
    assert ok and car.witness_from_x(*args, x)[0]


def test_limit_is_not_an_infeasibility_certificate():
    args = ((1, 1, 1), F(1), F(1), (F(4),) * 3, 'R2')
    assert car.lp_feasible_exact(*args, max_combos=0) == (None, None)
    assert car.lp_feasible_exact(*args) == (False, None)
