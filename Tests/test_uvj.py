"""Exact-search tests for the frozen U-V-XYZ eight-square interface.

Reference: docs/uvj-spec.md. Pure Fraction arithmetic; no Lean run, no numeric
oracle, no dependency on unfinished modules.
"""

import json
import subprocess
import sys
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

import pytest

from signfree.search import Model as LegacyModel, search as legacy_search
from signfree.uvj import UvjModel, report, search

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / 'examples' / 'uvj'


def model(text):
    return UvjModel.from_json(text)


def positives(rows):
    return {row.index for row in rows if row.positive}


def test_parsing_and_exact_numbers():
    m = model('{"U":"7/4","V":-1,"J":[1,1,1],"t_perp":"1/2"}')
    assert (m.u, m.v, m.j, m.t_perp) == (Q(7, 4), Q(-1), (Q(1), Q(1), Q(1)), Q(1, 2))
    assert m.is_v2
    m = model('{"U":1,"J":2}')
    assert (m.u, m.v, m.j, m.t_perp) == (Q(1), None, (Q(2), Q(2), Q(2)), Q(0))
    assert not m.is_v2
    m = model('{"U":0.5,"J":"1/7","V":0}')  # explicit zero stays v2; decimals stay exact
    assert (m.u, m.v) == (Q(1, 2), Q(0))
    for text in ['{}', '{"J":2}', '{"U":1}', '{"U":1,"J":2,"W":3}',
                 '{"U":1,"U":2,"J":3}', '{"U":true,"J":2}', '{"U":1,"J":true}',
                 '{"U":1,"J":[1,2]}', '{"U":1,"J":{"x":1}}', '{"U":1,"J":null}',
                 '{"U":1,"J":2,"V":null}', '{"U":1,"J":2,"V":[0]}',
                 '{"U":1,"J":2,"t_perp":null}', '{"U":NaN,"J":2}', '{"U":"2/0","J":2}']:
        with pytest.raises(ValueError):
            UvjModel.from_json(text)
    for args in [(0.5, (1, 1, 1)), (True, (1, 1, 1)), (1, (1, 1, 1), 0, False)]:
        with pytest.raises(ValueError):
            UvjModel(*args)


def test_spec_table_classes_and_witnesses():
    p = search(model('{"U":3,"V":0,"J":4,"t_perp":"1/2"}'))
    assert positives(p) == {0}
    w = p[0].witness
    assert (w.a, w.b, w.c, w.e, w.number_shift) == ((Q(0),) * 3, (Q(2),) * 3, Q(0), Q(0), Q(3, 2))
    assert p[0].record()['sum_field'] == ['off'] * 3
    assert p[0].record()['difference_field'] == ['real'] * 3
    assert p[1].violations == ('t_perp must vanish', 'dy * Jy < 0', 'dz * Jz < 0',
                               '4 * |U| > sum(d * J) - 4 * V')

    p = search(model('{"U":0,"V":0,"J":0,"t_perp":0}'))
    assert positives(p) == {0, 1, 2, 3}
    for row in p:  # all zero, and r = 0 without dividing by s = 0
        assert (row.witness.a, row.witness.b, row.witness.c, row.witness.e,
                row.witness.number_shift) == ((Q(0),) * 3, (Q(0),) * 3, Q(0), Q(0), Q(0))

    p = search(model('{"U":0,"V":-1,"J":0}'))
    assert positives(p) == {0, 1, 2, 3}
    for row in p:
        assert (row.witness.c, row.witness.e, row.witness.number_shift) == (Q(1, 4), Q(1, 4), Q(0))
        rec = row.record()
        assert rec['density_sum_field'] == 'real' and rec['density_difference_field'] == 'imaginary'

    p = search(model('{"U":1,"V":-1,"J":0}'))
    assert positives(p) == {0, 1, 2, 3}
    for row in p:
        assert (row.witness.c, row.witness.e, row.witness.number_shift) == (Q(0), Q(1, 2), Q(-1, 2))
        rec = row.record()
        assert rec['density_sum_field'] == 'off' and rec['density_difference_field'] == 'imaginary'

    p = search(model('{"U":-1,"V":-1,"J":0}'))
    assert positives(p) == {0, 1, 2, 3}
    for row in p:
        assert (row.witness.c, row.witness.e, row.witness.number_shift) == (Q(1, 2), Q(0), Q(1, 2))
        rec = row.record()
        assert rec['density_sum_field'] == 'real' and rec['density_difference_field'] == 'off'

    p = search(model('{"U":2,"V":-1,"J":0}'))  # pure density beyond the budget
    assert positives(p) == set()
    for row in p:
        assert row.violations == ('4 * |U| > sum(d * J) - 4 * V',)

    p = search(model('{"U":"1/2","V":-1,"J":1}'))  # all eight squares open
    assert positives(p) == {0}
    w = p[0].witness
    assert (w.a, w.b) == ((Q(1, 4),) * 3, (Q(1, 4),) * 3)
    assert (w.c, w.e, w.number_shift) == (Q(1, 8), Q(3, 8), Q(-1, 4))
    rec = p[0].record()
    assert rec['sum_field'] == ['imaginary'] * 3 and rec['difference_field'] == ['real'] * 3
    assert rec['density_sum_field'] == 'real' and rec['density_difference_field'] == 'imaginary'

    p = search(model('{"U":"7/4","V":-1,"J":1}'))  # budget boundary 4*U = s - 4*V
    assert positives(p) == {0}
    w = p[0].witness
    assert (w.a, w.b, w.c, w.e, w.number_shift) == ((Q(0),) * 3, (Q(1, 2),) * 3,
                                                    Q(0), Q(1, 2), Q(-1, 8))

    p = search(model('{"U":2,"V":-1,"J":1}'))  # U = 2 variant of the boundary point
    assert positives(p) == set()
    assert p[0].violations == ('4 * |U| > sum(d * J) - 4 * V',)

    p = search(model('{"U":1,"V":1,"J":4}'))  # class 0 fits the budget but V > 0
    assert positives(p) == set()
    assert p[0].violations == ('V > 0',)

    p = search(model('{"U":2,"V":-1,"J":[2,-1,-1]}'))
    assert positives(p) == {1}
    w = p[1].witness
    assert (w.a, w.b, w.c, w.e, w.number_shift) == ((Q(0), Q(-1, 2), Q(-1, 2)),
                                                    (Q(1), Q(0), Q(0)), Q(0), Q(1, 2), Q(0))
    rec = p[1].record()
    assert rec['sum_field'] == ['off', 'real', 'real']
    assert rec['difference_field'] == ['real', 'off', 'off']
    assert rec['density_sum_field'] == 'off' and rec['density_difference_field'] == 'imaginary'
    assert p[0].violations == ('dy * Jy < 0', 'dz * Jz < 0', '4 * |U| > sum(d * J) - 4 * V')

    p = search(model('{"U":2,"V":-1,"J":[2,-1,-1],"t_perp":1}'))  # hopping variant
    assert positives(p) == set()
    assert p[1].violations == ('t_perp must vanish',)
    assert p[0].violations == ('dy * Jy < 0', 'dz * Jz < 0', '4 * |U| > sum(d * J) - 4 * V')

    p = search(model('{"U":0,"V":-1,"J":[1,0,0]}'))  # zero axes do not pick a unique class
    assert positives(p) == {0, 1}
    for row in p[:2]:
        w = row.witness
        assert (w.a, w.b, w.c, w.e, w.number_shift) == ((Q(1, 4), Q(0), Q(0)),
                                                        (Q(1, 4), Q(0), Q(0)),
                                                        Q(1, 4), Q(1, 4), Q(0))
    assert p[2].violations == ('dx * Jx < 0',)
    assert p[3].violations == ('dx * Jx < 0',)


def test_grid_invariants():
    # Degenerate zero faces, mixed signs on every axis, attractive and repulsive
    # U and V, and hopping on and off. Positive rows must satisfy the frozen
    # Fits contract exactly: density, onsite, exchange, signs, bias, budget.
    for u, v, x, y, z, t in product(range(-2, 3), range(-2, 1), range(-2, 3),
                                    range(-2, 3), range(-2, 3), [0, 1]):
        m = UvjModel(u, (x, y, z), t, v)
        for row in search(m):
            d = row.d
            s = sum(sg * j for sg, j in zip(d, m.j))
            feasible = ((not t or row.index == 0)
                        and all(sg * j >= 0 for sg, j in zip(d, m.j))
                        and v <= 0 and 4 * abs(u) <= s - 4 * v)
            assert row.positive == feasible
            assert row.positive != bool(row.violations)
            if row.positive:
                w = row.witness
                q = max(v, min(u, -v))
                spin_u = u - q
                assert (w.c, w.e, w.number_shift) == ((-v - q) / 4, (-v + q) / 4, u / 2 - q)
                assert -2 * (w.c + w.e) == v and w.c >= 0 and w.e >= 0
                assert sum(w.b) - sum(w.a) == 2 * spin_u
                assert 4 * abs(spin_u) <= s
                for a, b, sg, j in zip(w.a, w.b, d, m.j):
                    assert 2 * (a + b) == j and sg * a >= 0 and sg * b >= 0


def test_legacy_mode_matches_old_search():
    # With V omitted the rows must equal the untouched v1 search, record for record.
    for u, x, y, z, t in product(range(-2, 3), range(-2, 3), range(-2, 3), range(-2, 3), [0, 1]):
        rows = search(UvjModel(u, (x, y, z), t))
        legacy = legacy_search(LegacyModel(u, (x, y, z), t))
        assert [row.record() for row in rows] == [dec.record() for dec in legacy]


def test_legacy_report_shape_is_unchanged():
    data = report(model('{"U":3,"J":4,"t_perp":"1/2"}'))
    assert data['ansatz'] == 'rung-spin-squares-v1'
    assert data['model'] == {'U': '3', 'J': ['4', '4', '4'], 't_perp': '1/2'}
    assert data['status'] == 'witness' and data['number_shift'] == '3/2'
    assert data['representative_J'] == ['4', '4', '4']
    assert set(data['classes'][0]) == {'c', 'R', 'd', 'violations', 'A', 'B',
                                       'sum_field', 'difference_field'}
    data = report(model('{"U":5,"J":1}'))
    assert data['status'] == 'outside_this_ansatz'
    assert data['number_shift'] == '5/2'  # legacy prints it even without a witness
    assert 'representative_J' not in data


def test_explicit_zero_v_selects_v2_but_keeps_physics():
    old = report(model('{"U":3,"J":4,"t_perp":"1/2"}'))
    new = report(model('{"U":3,"V":0,"J":4,"t_perp":"1/2"}'))
    assert old['ansatz'] == 'rung-spin-squares-v1'
    assert new['ansatz'] == 'rung-spin-density-squares-v2'
    assert 'V' not in old['model'] and new['model']['V'] == '0'
    assert new['number_shift'] == old['number_shift'] == '3/2'
    for o, n in zip(old['classes'], new['classes']):
        assert (o['c'], o['R'], o['d']) == (n['c'], n['R'], n['d'])
        # Only the budget line may differ textually: v2 states the extended form.
        assert len(o['violations']) == len(n['violations'])
        for a, b in zip(o['violations'], n['violations']):
            assert b == a or (a == '4 * |U| > sum(d * J)'
                              and b == '4 * |U| > sum(d * J) - 4 * V')
        if 'A' in o:
            assert (o['A'], o['B'], o['sum_field'], o['difference_field']) == \
                (n['A'], n['B'], n['sum_field'], n['difference_field'])
            assert (n['C'], n['E'], n['number_shift']) == ('0', '0', '3/2')
            assert n['density_sum_field'] == 'off' and n['density_difference_field'] == 'off'
        else:
            assert set(n) == set(o)


def test_v2_root_fields_only_with_a_solution():
    outside = report(model('{"U":5,"V":0,"J":1}'))
    assert outside['status'] == 'outside_this_ansatz'
    assert 'number_shift' not in outside and 'representative_J' not in outside
    assert outside['classes'][0]['violations'] == ('4 * |U| > sum(d * J) - 4 * V',)
    legacy = report(model('{"U":5,"J":1}'))
    assert legacy['number_shift'] == '5/2'
    assert legacy['classes'][0]['violations'] == ('4 * |U| > sum(d * J)',)


def test_density_only_report():
    data = report(model('{"U":1,"V":-1,"J":0}'))
    assert data['ansatz'] == 'rung-spin-density-squares-v2'
    assert data['model'] == {'U': '1', 'V': '-1', 'J': ['0', '0', '0'], 't_perp': '0'}
    assert data['status'] == 'witness' and data['number_shift'] == '-1/2'
    assert data['representative_J'] == ['0', '0', '0']
    for row in data['classes']:
        assert (row['C'], row['E'], row['number_shift']) == ('0', '1/2', '-1/2')
        assert row['density_sum_field'] == 'off' and row['density_difference_field'] == 'imaginary'
        assert row['A'] == ['0', '0', '0'] and row['B'] == ['0', '0', '0']


def test_sign_flipped_axes_are_a_basis_change():
    flipped = search(UvjModel(0, (-2, -3, 4), 0, -1))
    plain = search(UvjModel(0, (2, 3, 4), 0, -1))
    assert positives(flipped) == {3} and positives(plain) == {0}
    wf, wp, d = flipped[3].witness, plain[0].witness, flipped[3].d
    assert tuple(d[k] * wf.a[k] for k in range(3)) == wp.a
    assert tuple(d[k] * wf.b[k] for k in range(3)) == wp.b
    assert (wf.c, wf.e, wf.number_shift) == (wp.c, wp.e, wp.number_shift)


def test_all_negative_axes_stay_outside():
    rows = search(UvjModel(0, (-1, -1, -1), 0, -1))
    assert positives(rows) == set()
    assert all(any(v.endswith('< 0') for v in row.violations) for row in rows)


def test_zero_sum_degenerate_boundary():
    rows = search(UvjModel(2, (0, 0, 0), 0, -2))  # 4*|U| = -4*V exactly
    assert positives(rows) == {0, 1, 2, 3}
    for row in rows:
        w = row.witness
        assert (w.a, w.b) == ((Q(0),) * 3, (Q(0),) * 3)
        assert (w.c, w.e, w.number_shift) == (Q(0), Q(1), Q(-1))
    rows = search(UvjModel(Q(-1, 2), (0, 0, 0), 0, -1))  # interior of the density window
    assert positives(rows) == {0, 1, 2, 3}
    for row in rows:
        w = row.witness
        assert (w.c, w.e, w.number_shift) == (Q(3, 8), Q(1, 8), Q(1, 4))


def test_reports_are_json_serializable():
    for text in ['{"U":1,"V":-1,"J":0}', '{"U":2,"V":-1,"J":[2,-1,-1],"t_perp":1}',
                 '{"U":"1/2","V":-1,"J":1}', '{"U":5,"V":0,"J":1}',
                 '{"U":3,"J":4,"t_perp":"1/2"}']:
        payload = json.dumps(report(model(text)), allow_nan=False)
        assert 'NaN' not in payload and 'Infinity' not in payload


def test_examples_directory():
    paths = sorted(EXAMPLES.glob('*.json'))
    assert paths, 'expected model JSON files under examples/uvj'
    seen = {}
    for path in paths:
        rows = search(UvjModel.from_json(path.read_text(encoding='utf-8')))
        assert len(rows) == 4
        seen[path.stem] = positives(rows)
    assert seen['exchange_boundary'] == {0}
    assert seen['all_zero'] == {0, 1, 2, 3}
    assert seen['density_pair'] == {0, 1, 2, 3}
    assert seen['density_difference'] == {0, 1, 2, 3}
    assert seen['density_sum'] == {0, 1, 2, 3}
    assert seen['density_over_budget'] == set()
    assert seen['eight_squares'] == {0}
    assert seen['density_boundary'] == {0}
    assert seen['density_boundary_over'] == set()
    assert seen['repulsive_density'] == set()
    assert seen['rotated_density'] == {1}
    assert seen['rotated_density_hopping'] == set()
    assert seen['zero_axis'] == {0, 1}


def test_uvj_does_not_import_unfinished_modules():
    code = ('import sys; import signfree.uvj; '
            "assert not {'signfree.uvj_certificate', 'signfree.uvj_oracle'} & set(sys.modules)")
    done = subprocess.run([sys.executable, '-c', code], cwd=str(ROOT),
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert done.returncode == 0, done.stdout.decode('utf-8', errors='replace')
