"""Render closed Lean propositions. No raw input strings become Lean code."""

from fractions import Fraction
from pathlib import Path
import re
import subprocess

from .search import CLASSES


def _scalar(value):
    return '({})'.format(Fraction(value))


def _vector(values):
    return '![' + ', '.join(_scalar(x) for x in values) + ']'


def render(model, decisions):
    """A positive certificate checks the actual A,B, not just existence in the region.

    A negative one rules out all A,B in the given class by the proved converse.
    The four statements together cover the complete finite list of symmetries.
    """
    if tuple(row.index for row in decisions) != tuple(range(len(CLASSES))):
        raise ValueError('Supply exactly one ordered decision per symmetry')
    src = ['import Detmc', '', 'open DQMC DQMC.Rung', 'namespace Generated', '']
    for row in decisions:
        args = '{} {} {} {}'.format(row.index, _scalar(model.u), _scalar(model.t_perp),
                                    _vector(model.j))
        name = 'class{}'.format(row.index)
        if row.witness is None:
            src.extend([
                'theorem {} : ¬ ∃ A B, Witness {} A B := by'.format(name, args),
                '  rw [witness_iff]',
                '  norm_num [Compatible, Cone.Region, d, Fin.sum_univ_succ, Fin.forall_fin_succ]',
            ])
        else:
            a, b = _vector(row.witness.a), _vector(row.witness.b)
            src.extend([
                'theorem {} : Certified {} {} {} := by'.format(name, args, a, b),
                '  apply Witness.sound',
                '  constructor',
                '  · norm_num [Compatible]',
                '  · constructor <;> norm_num [d, Fin.sum_univ_succ, Fin.forall_fin_succ]',
            ])
        src.extend(['#print axioms ' + name, ''])
    return '\n'.join(src + ['end Generated', ''])


def check(source):
    """Run the local, pinned project. Call only with the internally generated source."""
    run = subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=str(Path(__file__).resolve().parents[1]),
                         input=source.encode('utf-8'), stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = run.stdout.decode('utf-8', errors='replace')
    if run.returncode != 0:
        raise RuntimeError('Lean rejected the certificate. Run `lake build` first.\n' + log)
    accepted = {}
    for i in range(len(CLASSES)):
        name = 'Generated.class{}'.format(i)
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
        if not match:
            raise RuntimeError('Missing axiom report for {}:\n{}'.format(name, log))
        axioms = {x.strip() for x in match.group(1).split(',') if x.strip()}
        if not axioms <= {'propext', 'Classical.choice', 'Quot.sound'}:
            raise RuntimeError('Unexpected axiom in {}: {}'.format(name, sorted(axioms)))
        accepted[name] = sorted(axioms)
    return accepted
