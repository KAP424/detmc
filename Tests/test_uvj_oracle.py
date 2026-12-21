"""Tests for the independent v2 CAR oracle (signfree/uvj_oracle.py).

Positive cases use the deterministic witnesses of docs/uvj-spec.md; negative
cases corrupt exactly one ingredient each: the nonzero number shift, the
density square signs, and the odd-field phase (caught per generator by the
antilinear compatibility check, not by the Hamiltonian rewrite).
"""

import pytest

from signfree.uvj_oracle import check_channel

ALL_CLASSES = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]


def _assert_clean(result):
    assert result['min_real_det'] >= 0
    assert max(result['max_residuals'].values()) < 1e-10


def test_zero_free_all_classes_no_division():
    for d in ALL_CLASSES:
        result = check_channel(0, 0, [0, 0, 0], 0, d, [0, 0, 0], [0, 0, 0],
                               0, 0, 0)
        assert result['min_real_det'] == pytest.approx(16.)
        _assert_clean(result)


def test_pure_density_all_classes():
    # (U,V,J)=(0,-1,0): A=B=0, C=E=1/4, lambda=0 (docs/uvj-spec.md table)
    for d in ALL_CLASSES:
        result = check_channel(0, -1, [0, 0, 0], 0, d, [0, 0, 0], [0, 0, 0],
                               0.25, 0.25, 0)
        _assert_clean(result)


def test_density_difference_only_all_classes():
    # (U,V,J)=(1,-1,0): C=0, E=1/2, number_shift=-1/2 (fixed point)
    for d in ALL_CLASSES:
        result = check_channel(1, -1, [0, 0, 0], 0, d, [0, 0, 0], [0, 0, 0],
                               0, 0.5, -0.5)
        _assert_clean(result)


def test_density_sum_only_all_classes():
    # (U,V,J)=(-1,-1,0): C=1/2, E=0, number_shift=+1/2
    for d in ALL_CLASSES:
        result = check_channel(-1, -1, [0, 0, 0], 0, d, [0, 0, 0], [0, 0, 0],
                               0.5, 0, 0.5)
        _assert_clean(result)


def test_number_shift_flip_rejected():
    # (U,V,J)=(1,-1,0) with number_shift=+1/2 instead of -1/2 must be rejected.
    with pytest.raises(ValueError, match='number_shift'):
        check_channel(1, -1, [0, 0, 0], 0, (1, 1, 1), [0, 0, 0], [0, 0, 0],
                      0, 0.5, 0.5)


def test_density_square_sign_rejected():
    # Corrupting C or E to a negative value violates the density channel.
    with pytest.raises(ValueError, match='density_sign'):
        check_channel(0, -1, [0, 0, 0], 0, (1, 1, 1), [0, 0, 0], [0, 0, 0],
                      -0.25, 0.25, 0)
    with pytest.raises(ValueError, match='density_sign'):
        check_channel(0, -1, [0, 0, 0], 0, (1, 1, 1), [0, 0, 0], [0, 0, 0],
                      0.25, -0.25, 0)


def test_density_match_rejected_for_repulsive_v():
    # (U,V,J)=(1,1,4): the budget holds in class 0 but V>0 cannot come from
    # C,E >= 0, so any attempt fails the density coefficient match.
    with pytest.raises(ValueError, match='density_match'):
        check_channel(1, 1, [4, 4, 4], 0, (1, 1, 1), [0, 0, 0], [2, 2, 2],
                      0, 0, 1.5)


def test_pure_density_over_budget_rejected():
    # (U,V,J)=(2,-1,0): s=0 forces U_s=0, but the projection gives U_s=1.
    with pytest.raises(ValueError, match='bias_match'):
        check_channel(2, -1, [0, 0, 0], 0, (1, 1, 1), [0, 0, 0], [0, 0, 0],
                      0, 0.5, 0)


def test_old_boundary_class0_with_hopping():
    # (U,V,J,t)=(3,0,4,1/2): A=0, B=2, C=E=0, lambda=3/2; class 0 only.
    result = check_channel(3, 0, [4, 4, 4], 0.5, (1, 1, 1), [0, 0, 0],
                           [2, 2, 2], 0, 0, 1.5)
    _assert_clean(result)
    # same numbers in class 1 break the Delta_x field phase (t_perp=0 here)
    with pytest.raises(ValueError, match='field'):
        check_channel(3, 0, [4, 4, 4], 0, (1, -1, -1), [0, 0, 0], [2, 2, 2],
                      0, 0, 1.5)
    # with t_perp=1/2 the real interlayer hop is incompatible with class 1
    with pytest.raises(ValueError, match='kinetic'):
        check_channel(3, 0, [4, 4, 4], 0.5, (1, -1, -1), [0, 0, 0],
                      [2, 2, 2], 0, 0, 1.5)


def test_eight_channels_on_class0():
    # (U,V,J)=(1/2,-1,1): A=B=1/4, C=1/8, E=3/8, lambda=-1/4
    result = check_channel(0.5, -1, [1, 1, 1], 0, (1, 1, 1), [0.25] * 3,
                           [0.25] * 3, 0.125, 0.375, -0.25)
    _assert_clean(result)


def test_u74_boundary_and_its_neighbor():
    # (U,V,J)=(7/4,-1,1): A=0, B=1/2, C=0, E=1/2, lambda=-1/8
    result = check_channel(1.75, -1, [1, 1, 1], 0, (1, 1, 1), [0, 0, 0],
                           [0.5] * 3, 0, 0.5, -0.125)
    _assert_clean(result)
    # U=2 with the same shape: consistent lambda=0, but the bias budget fails.
    with pytest.raises(ValueError, match='bias_match'):
        check_channel(2, -1, [1, 1, 1], 0, (1, 1, 1), [0, 0, 0], [0.5] * 3,
                      0, 0.5, 0)


def test_anisotropic_class1_and_kinetic_rejection():
    # (U,V,J)=(2,-1,(2,-1,-1)): A=(0,-1/2,-1/2), B=(1,0,0), C=0, E=1/2, lambda=0
    result = check_channel(2, -1, [2, -1, -1], 0, (1, -1, -1),
                           [0, -0.5, -0.5], [1, 0, 0], 0, 0.5, 0)
    _assert_clean(result)
    with pytest.raises(ValueError, match='kinetic'):
        check_channel(2, -1, [2, -1, -1], 1, (1, -1, -1),
                      [0, -0.5, -0.5], [1, 0, 0], 0, 0.5, 0)


def test_zero_axis_admits_two_classes():
    # (U,V,J)=(0,-1,(1,0,0)): the same witness numbers pass classes 0 and 1.
    for d in [(1, 1, 1), (1, -1, -1)]:
        result = check_channel(0, -1, [1, 0, 0], 0, d, [0.25, 0, 0],
                               [0.25, 0, 0], 0.25, 0.25, 0)
        _assert_clean(result)


def test_odd_field_phase_rejected_per_generator():
    # Coefficients consistent with (U,J)=(2,(4,4,4)) but with A_x < 0: the
    # derived real field on Sigma_x anticommutes with the class-0 Kramers
    # operator, so the per-generator antilinear check must fire before any
    # Hamiltonian-level rewrite could.
    with pytest.raises(ValueError, match='field'):
        check_channel(2, 0, [4, 4, 4], 0, (1, 1, 1), [-1, 1, 1], [3, 1, 1],
                      0, 0, 1)


def test_longer_path_stays_clean():
    # Slightly longer Monte Carlo run for the fixed density point.
    result = check_channel(1, -1, [0, 0, 0], 0, (1, 1, 1), [0, 0, 0],
                           [0, 0, 0], 0, 0.5, -0.5,
                           seed=17, samples=64, slices=8, dt=0.0625)
    _assert_clean(result)
