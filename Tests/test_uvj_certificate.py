"""CLI and Lean-certificate tests for the explicit-V U-V-XYZ pipeline.

Reference: docs/uvj-spec.md and the 11-field Certified of Detmc/UVJCertificate.
Lean-gated tests (DETMC_LEAN=1) verify all four classes against the kernel,
including the forged number_shift and forged coefficient refusals.
"""

import json
import os
from dataclasses import replace
from pathlib import Path

import pytest

from signfree.__main__ import main
from signfree.uvj import UvjModel, search
from signfree.uvj_certificate import check, render

EXAMPLES = Path(__file__).resolve().parents[1] / 'examples'
UVJ = EXAMPLES / 'uvj'
LEAN = pytest.mark.skipif(os.environ.get('DETMC_LEAN') != '1', reason='requires lake build')


def model(name):
    return UvjModel.from_json((UVJ / (name + '.json')).read_text(encoding='utf-8'))


def rows(name):
    return search(model(name))


def test_render_positive_shape():
    source = render(model('density_difference'), rows('density_difference'))
    assert source.count('#print axioms') == 4
    assert source.count('∧ numberShift') == 4
    assert 'numberShift (1) (0) (1/2) = (-1/2)' in source
    assert 'Certified 2 (1) (-1) (0)' in source
    assert '¬ ∃ A B C E' not in source


def test_render_negative_rows():
    source = render(model('rotated_density'), rows('rotated_density'))
    assert source.count('¬ ∃ A B C E, Witness') == 3
    assert 'Certified 1 (2) (-1) (0)' in source
    assert 'numberShift (2) (0) (1/2) = (0)' in source


def test_render_rejects_legacy_and_unordered_rows():
    legacy = UvjModel.from_json('{"U":1,"J":2}')
    with pytest.raises(ValueError):
        render(legacy, search(legacy))
    good = rows('density_difference')
    with pytest.raises(ValueError):
        render(model('density_difference'), (good[1],) + good[1:])


def test_cli_v2_report_numeric_and_emit(tmp_path, capsys):
    dest = tmp_path / 'GeneratedUVJ.lean'
    path = str(UVJ / 'density_difference.json')
    assert main([path, '--numeric']) == 0
    data = json.loads(capsys.readouterr().out)
    assert data['ansatz'] == 'rung-spin-density-squares-v2'
    assert data['model'] == {'U': '1', 'V': '-1', 'J': ['0', '0', '0'], 't_perp': '0'}
    assert data['status'] == 'witness' and data['number_shift'] == '-1/2'
    assert data['representative_J'] == ['0', '0', '0']
    assert data['lean'] == 'not_run'
    for item in data['classes']:
        assert (item['C'], item['E'], item['number_shift']) == ('0', '1/2', '-1/2')
        assert item['density_sum_field'] == 'off' and item['density_difference_field'] == 'imaginary'
        assert item['numeric']['min_real_det'] >= 0.0
        assert item['numeric']['samples'] == 16 and item['numeric']['slices'] == 4
    assert main([path, '--emit-lean', str(dest)]) == 0
    assert dest.read_text(encoding='utf-8') == render(model('density_difference'),
                                                      rows('density_difference'))
    assert main([path, '--emit-lean', str(dest)]) == 1


def test_cli_v1_path_unchanged(capsys):
    assert main([str(EXAMPLES / 'boundary.json')]) == 0
    data = json.loads(capsys.readouterr().out)
    assert data['ansatz'] == 'rung-spin-squares-v1'
    assert data['model'] == {'U': '3', 'J': ['4', '4', '4'], 't_perp': '1/2'}
    assert data['status'] == 'witness' and data['number_shift'] == '3/2'
    assert data['representative_J'] == ['4', '4', '4'] and data['lean'] == 'not_run'
    assert set(data['classes'][0]) == {'c', 'R', 'd', 'violations', 'A', 'B',
                                       'sum_field', 'difference_field'}
    assert main([str(EXAMPLES / 'outside.json')]) == 0
    data = json.loads(capsys.readouterr().out)
    assert data['status'] == 'outside_this_ansatz'
    assert data['number_shift'] == '3/2' and 'representative_J' not in data


def test_cli_explicit_zero_v_dispatch(capsys):
    assert main([str(UVJ / 'exchange_boundary.json')]) == 0
    data = json.loads(capsys.readouterr().out)
    assert data['ansatz'] == 'rung-spin-density-squares-v2'
    assert data['model']['V'] == '0' and data['number_shift'] == '3/2'
    assert data['classes'][0]['C'] == '0' and data['classes'][0]['E'] == '0'
    assert data['classes'][1]['violations'][0] == 't_perp must vanish'


def test_published_examples_are_current():
    assert (UVJ / 'DensityDifference.lean').read_text(encoding='utf-8') == \
        render(model('density_difference'), rows('density_difference'))
    assert (UVJ / 'RotatedDensity.lean').read_text(encoding='utf-8') == \
        render(model('rotated_density'), rows('rotated_density'))


@LEAN
@pytest.mark.parametrize('name', ['exchange_boundary', 'all_zero', 'density_pair',
                                  'density_difference', 'density_sum', 'density_over_budget',
                                  'eight_squares', 'density_boundary', 'density_boundary_over',
                                  'repulsive_density', 'rotated_density',
                                  'rotated_density_hopping', 'zero_axis'])
def test_kernel_accepts_uvj_examples(name):
    assert len(check(render(model(name), rows(name)))) == 4


@LEAN
def test_cli_v2_check_reports_axioms(capsys):
    assert main([str(UVJ / 'density_difference.json'), '--check']) == 0
    data = json.loads(capsys.readouterr().out)
    assert data['lean']['status'] == 'checked'
    assert set(data['lean']['axioms']) == {'Generated.class0', 'Generated.class1',
                                           'Generated.class2', 'Generated.class3'}
    assert all(axiom in {'propext', 'Classical.choice', 'Quot.sound'}
               for report in data['lean']['axioms'].values() for axiom in report)


@LEAN
def test_kernel_refuses_forged_number_shift():
    source = render(model('density_difference'), rows('density_difference'))
    forged = source.replace('= (-1/2)', '= (1/2)')
    assert forged != source
    with pytest.raises(RuntimeError, match='Lean rejected'):
        check(forged)


@LEAN
def test_kernel_refuses_forged_spin_coefficient():
    source = render(model('density_difference'), rows('density_difference'))
    forged = source.replace('![(0), (0), (0)] ![(0), (0), (0)]',
                            '![(1), (0), (0)] ![(0), (0), (0)]', 1)
    assert forged != source
    with pytest.raises(RuntimeError, match='Lean rejected'):
        check(forged)


@LEAN
def test_kernel_refuses_false_no_go():
    good = rows('density_difference')
    forged = (replace(good[0], witness=None, violations=('forged',)),) + good[1:]
    with pytest.raises(RuntimeError, match='Lean rejected'):
        check(render(model('density_difference'), forged))
