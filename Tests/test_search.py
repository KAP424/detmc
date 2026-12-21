from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
import json
import os
from pathlib import Path

import pytest

from signfree import Model, search
from signfree.__main__ import main
from signfree.certificate import check, render


EXAMPLES = Path(__file__).resolve().parents[1] / 'examples'
LEAN = pytest.mark.skipif(os.environ.get('DETMC_LEAN') != '1', reason='requires lake build')


def model(name):
    return Model.from_json((EXAMPLES / (name + '.json')).read_text(encoding='utf-8'))


@pytest.mark.parametrize('name, expected', [('boundary', [0]), ('outside', []), ('rotated', [1]),
                                            ('blocked', []), ('zero', [0, 1, 2, 3])])
def test_examples(name, expected):
    assert [r.index for r in search(model(name)) if r.witness] == expected


def test_exact_boundaries_and_parsing():
    assert Model.from_json('{"U":0.1,"J":"1/7"}').u == Q(1, 10)
    assert not any(r.witness for r in search(Model(3, [4, 4, 4 - Q(1, 10**25)])))
    for text in ['{}', '{"U":true,"J":2}', '{"U":3,"J":[1]}', '{"U":1,"J":"2/0"}',
                 '{"U":1,"J":1,"V":1}', '{"U":1,"U":2,"J":3}', '{"U":NaN,"J":2}']:
        with pytest.raises(ValueError):
            Model.from_json(text)


def test_grid():
    # Includes degenerate zero faces, mixed signs, and attractive as well as repulsive U.
    for u, x, y, z, t in product(range(-2, 3), range(-2, 3), range(-2, 3), range(-2, 3), [0, 1]):
        m = Model(u, (x, y, z), t)
        for row in search(m):
            wf = row.witness
            feasible = (not t or row.index == 0) and all(q * j >= 0 for q, j in zip(row.d, m.j))
            assert bool(wf) == (feasible and 4 * abs(u) <= sum(map(abs, m.j)))
            assert bool(row.violations) != bool(wf)
            if wf:
                assert sum(wf.b) - sum(wf.a) == 2 * m.u
                for a, b, q, j in zip(wf.a, wf.b, row.d, m.j):
                    assert 2 * (a + b) == j and a * q >= 0 and b * q >= 0


def test_new_file_only(tmp_path, capsys):
    dest = tmp_path / 'Generated.lean'
    argv = [str(EXAMPLES / 'boundary.json'), '--emit-lean', str(dest)]
    assert main(argv) == 0
    assert json.loads(capsys.readouterr().out)['lean'] == 'not_run'
    assert dest.read_text(encoding='utf-8').count('#print axioms') == 4
    assert main(argv) == 1


def test_representative_only_for_accepted_channels(capsys):
    for name in ('rotated', 'blocked'):
        assert main([str(EXAMPLES / (name + '.json'))]) == 0
        report = json.loads(capsys.readouterr().out)
        if name == 'rotated':
            assert report['representative_J'] == ['3', '2', '1']
        else:
            assert 'representative_J' not in report


def test_published_example_is_current():
    m = model('boundary')
    assert (EXAMPLES / 'Boundary.lean').read_text(encoding='utf-8') == render(m, search(m))


@LEAN
@pytest.mark.parametrize('name', ['boundary', 'outside', 'rotated', 'blocked', 'zero'])
def test_kernel_accepts(name):
    m = model(name)
    assert len(check(render(m, search(m)))) == 4


@LEAN
def test_kernel_refuses_bad_witness_and_false_no_go():
    m = model('boundary')
    first, *rest = search(m)
    bad = replace(first.witness, a=(1, 0, 0))
    for forged in (bad, None):
        with pytest.raises(RuntimeError, match='Lean rejected'):
            check(render(m, [replace(first, witness=forged)] + rest))
