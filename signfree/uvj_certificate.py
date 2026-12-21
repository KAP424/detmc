"""Render closed Lean propositions for the U-V-XYZ eight-square certificate.

Mirrors certificate.py for the v2 family: one theorem per Kramers class,
positives built through ``Witness.sound`` and additionally pinning the exact
``numberShift U C E`` value, negatives ruling out all real ``A B C E`` through
the proved converse. No raw input strings become Lean code.
"""

from fractions import Fraction
from pathlib import Path
import re
import subprocess

CLASSES_COUNT = 4


def _scalar(value):
    return '({})'.format(Fraction(value))


def _vector(values):
    return '![' + ', '.join(_scalar(x) for x in values) + ']'


def render(model, rows):
    """Four closed propositions for one explicit-V model, ordered by class."""
    if not model.is_v2:
        raise ValueError('The UVJ certificate renderer needs an explicit V')
    if tuple(row.index for row in rows) != tuple(range(CLASSES_COUNT)):
        raise ValueError('Supply exactly one ordered row per Kramers symmetry')
    u, v, t, j = _scalar(model.u), _scalar(model.v), _scalar(model.t_perp), _vector(model.j)
    src = ['import Detmc', '', 'open DQMC DQMC.UVJ', 'namespace Generated', '']
    for row in rows:
        name = 'class{}'.format(row.index)
        if row.witness is None:
            args = '{} {} {} {} {}'.format(row.index, u, v, t, j)
            src.extend([
                'theorem {} : ¬ ∃ A B C E, Witness {} A B C E := by'.format(name, args),
                '  rw [witness_iff]',
                '  norm_num [Rung.Compatible, Region, Rung.d, Fin.sum_univ_succ, '
                'Fin.forall_fin_succ]',
            ])
        else:
            w = row.witness
            a, b = _vector(w.a), _vector(w.b)
            c, e, shift = _scalar(w.c), _scalar(w.e), _scalar(w.number_shift)
            args = '{} {} {} {} {} {} {} {} {}'.format(row.index, u, v, t, j, a, b, c, e)
            src.extend([
                # The conjunction pins the one-body correction: a forged number_shift
                # fails here even though fits.density stays true.
                'theorem {} : Certified {} ∧ numberShift {} {} {} = {} := by'.format(
                    name, args, u, c, e, shift),
                '  constructor',
                '  · apply Witness.sound',
                '    constructor',
                '    · norm_num [Rung.Compatible]',
                '    · constructor',
                '      · constructor <;> norm_num [Rung.d, spinU, Fin.sum_univ_succ, '
                'Fin.forall_fin_succ]',
                '      · norm_num',
                '      · norm_num',
                '      · norm_num',
                '  · norm_num [numberShift]',
            ])
        src.extend(['#print axioms ' + name, ''])
    return '\n'.join(src + ['end Generated', ''])


def check(source):
    """Run the local, pinned project. Call only with the internally generated source."""
    run = subprocess.run(['lake', 'env', 'lean', '--stdin'],
                         cwd=str(Path(__file__).resolve().parents[1]),
                         input=source.encode('utf-8'), stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    log = run.stdout.decode('utf-8', errors='replace')
    if run.returncode != 0:
        raise RuntimeError('Lean rejected the certificate. Run `lake build` first.\n' + log)
    accepted = {}
    for i in range(CLASSES_COUNT):
        name = 'Generated.class{}'.format(i)
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
        if not match:
            raise RuntimeError('Missing axiom report for {}:\n{}'.format(name, log))
        axioms = {x.strip() for x in match.group(1).split(',') if x.strip()}
        if not axioms <= {'propext', 'Classical.choice', 'Quot.sound'}:
            raise RuntimeError('Unexpected axiom in {}: {}'.format(name, sorted(axioms)))
        accepted[name] = sorted(axioms)
    return accepted
