"""Run with python -m signfree examples/boundary.json [--check] [--numeric].

A model with an explicit V (including 0) takes the second-stage U-V-XYZ
pipeline; without V everything stays on the first-stage six-square pipeline,
unchanged.
"""

import argparse
import json
from pathlib import Path
import sys

from . import Model, search
from .certificate import check, render
from .uvj import UvjModel
from .uvj import report as uvj_report, search as uvj_search
from .uvj_certificate import check as uvj_check, render as uvj_render


def main(argv=None):
    parser = argparse.ArgumentParser(
        description='Bilayer U–Jx–Jy–Jz sign-free channel synthesis (six or eight squares)')
    parser.add_argument('model', type=Path,
                        help='JSON input: U, J (scalar or xyz list), optional t_perp and V')
    parser.add_argument('--check', action='store_true',
                        help='verify all four cases with Lean after lake build')
    parser.add_argument('--numeric', action='store_true',
                        help='also run the optional Fock-space cross-check')
    parser.add_argument('--emit-lean', type=Path, metavar='FILE',
                        help='write a NEW, standalone .lean certificate')
    args = parser.parse_args(argv)
    try:
        text = args.model.read_text(encoding='utf-8-sig')
        selected = UvjModel.from_json(text)
        if selected.is_v2:
            rows = uvj_search(selected)
            source = uvj_render(selected, rows)
            report = uvj_report(selected)
        else:
            model = Model.from_json(text)
            rows = search(model)
            source = render(model, rows)
            report = {'ansatz': 'rung-spin-squares-v1', 'model': model.record(),
                      'status': ('witness' if any(r.witness for r in rows) else 'outside_this_ansatz'),
                      'number_shift': str(model.u / 2), 'lean': 'not_run',
                      'classes': [r.record() for r in rows]}
            # This is a local interaction orbit, not a proof of novelty. Nonidentity
            # layer rotations are only used by admitted classes at zero t_perp.
            if report['status'] == 'witness':
                report['representative_J'] = [str(abs(j)) for j in model.j]
        if args.check:
            report['lean'] = {'status': 'checked',
                              'axioms': (uvj_check if selected.is_v2 else check)(source)}
        if args.numeric:
            if selected.is_v2:
                from .uvj_oracle import check_channel
                for item, row in zip(report['classes'], rows):
                    w = row.witness
                    if w is not None:
                        item['numeric'] = check_channel(selected.u, selected.v, selected.j,
                                                        selected.t_perp, row.d, w.a, w.b,
                                                        w.c, w.e, w.number_shift)
            else:
                from .oracle import check_channel
                for item, row in zip(report['classes'], rows):
                    if row.witness:
                        item['numeric'] = check_channel(model.u, model.j, model.t_perp, row.d,
                                                        row.witness.a, row.witness.b)
        if args.emit_lean:
            with args.emit_lean.open('x', encoding='utf-8', newline='\n') as stream:
                stream.write(source)
        print(json.dumps(report, indent=2, ensure_ascii=True, allow_nan=False))
    except (OSError, ValueError, RuntimeError, ArithmeticError, ImportError) as error:
        print('signfree: {}'.format(error), file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
