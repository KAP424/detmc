import numpy as np
import pytest

from signfree import Model, search
from signfree.oracle import _annihilator, check_channel


def test_car():
    ops = [_annihilator(i) for i in range(4)]
    for i, a in enumerate(ops):
        for j, b in enumerate(ops):
            np.testing.assert_array_equal(a @ b + b @ a, np.zeros((16, 16)))
            np.testing.assert_array_equal(a @ b.T + b.T @ a, (i == j) * np.eye(16))


@pytest.mark.parametrize('index, exchange', enumerate([(3, 2, 1), (3, -2, -1),
                                                       (-3, 2, -1), (-3, -2, 1)]))
def test_all_classes(index, exchange):
    m = Model(1, exchange, int(index == 0))
    row = search(m)[index]
    result = check_channel(m.u, m.j, m.t_perp, row.d, row.witness.a, row.witness.b)
    assert result['min_real_det'] >= 0
    assert max(result['max_residuals'].values()) < 1e-10


def test_reject_forgery():
    with pytest.raises(ValueError, match='fock_rewrite'):
        check_channel(3, [4] * 3, 0, (1, 1, 1), [0] * 3, [1] * 3)
    with pytest.raises(ValueError, match='kinetic'):
        check_channel(3, [4, -4, -4], 1, (1, -1, -1), [0, -2, -2], [2, 0, 0])
    with pytest.raises(ValueError, match='field'):
        check_channel(3, [4] * 3, 0, (1, 1, 1), [-1] * 3, [2] * 3)


def test_free_weight():
    result = check_channel(0, [0] * 3, 0, (1, 1, 1), [0] * 3, [0] * 3)
    assert result['min_real_det'] == pytest.approx(16.)


def test_noncanonical_fierz_witness():
    # S_x² = S_y² = S_z² on the four local states; only the sum B-A is fixed.
    result = check_channel(1, [4, 4, 6], 0, (1, 1, 1), [1.5, 1, 0], [.5, 1, 3])
    assert result['max_residuals']['fock_rewrite'] < 1e-12
