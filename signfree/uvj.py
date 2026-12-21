"""Exact rational search for the bilayer U-V-XYZ eight-square ansatz.

Frozen interface: docs/uvj-spec.md. Every coefficient, phase label and
rejection reason comes from exact Fraction arithmetic; there are no floats,
no numerical optimizers and no dependency on unfinished modules. Omitting V
reproduces the legacy six-square search (signfree.search) unchanged; any
explicit V, including zero, selects the v2 spin-plus-density construction.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
import json
from typing import Any, Dict, Optional, Tuple

from .search import CLASSES, Model as LegacyModel, search as legacy_search

Axes = Tuple[Q, Q, Q]

V1_ANSATZ = 'rung-spin-squares-v1'
V2_ANSATZ = 'rung-spin-density-squares-v2'


def _rational(value):
    if isinstance(value, bool) or not isinstance(value, (int, str, Q)):
        raise ValueError('Use integers or exact rational/decimal strings, not floats or booleans')
    try:
        return Q(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError('Invalid rational: {!r}'.format(value)) from exc


def _object(pairs):
    data = {}
    for key, value in pairs:
        if key in data:
            raise ValueError('Duplicate model key: ' + key)
        data[key] = value
    return data


@dataclass(frozen=True)
class UvjModel:
    """Hubbard U, optional explicit density V, XYZ exchange and real hopping.

    v is None for the legacy V-free model; an explicitly given value, including
    zero, selects the v2 spin-plus-density ansatz.
    """

    u: Q
    j: Axes
    t_perp: Q = Q(0)
    v: Optional[Q] = None

    def __post_init__(self):
        if not isinstance(self.j, (tuple, list)) or len(self.j) != 3:
            raise ValueError('J must have three entries in x, y, z order')
        object.__setattr__(self, 'u', _rational(self.u))
        object.__setattr__(self, 't_perp', _rational(self.t_perp))
        object.__setattr__(self, 'v', None if self.v is None else _rational(self.v))
        object.__setattr__(self, 'j', tuple(map(_rational, self.j)))

    @property
    def is_v2(self):
        return self.v is not None

    @classmethod
    def from_json(cls, text):
        obj = json.loads(text, object_pairs_hook=_object, parse_float=str)
        if not isinstance(obj, dict):
            raise ValueError('Expected a JSON object with U and J')
        missing = {'U', 'J'} - set(obj)
        unknown = set(obj) - {'U', 'J', 'V', 't_perp'}
        if missing:
            raise ValueError('Missing model key(s): ' + ', '.join(sorted(missing)))
        if unknown:
            raise ValueError('Unknown model key(s): ' + ', '.join(sorted(unknown)))
        if 'V' in obj and obj['V'] is None:
            raise ValueError('V must be a rational when given, not null')
        j = obj['J']
        return cls(obj['U'], j if isinstance(j, list) else [j] * 3,
                   obj.get('t_perp', 0), obj.get('V'))

    def record(self):
        data = {'U': str(self.u)}
        if self.v is not None:
            data['V'] = str(self.v)
        data['J'] = list(map(str, self.j))
        data['t_perp'] = str(self.t_perp)
        return data


@dataclass(frozen=True)
class UvjWitness:
    """Deterministic witness: signed spin squares plus density squares.

    A, B enter +A Sigma_k^2 - B Delta_k^2 with sign and field parity d; C, E
    enter -C N^2 + E L^2 with a real sum field and an imaginary difference
    field; the shared one-body correction is U/2 + 2*(C - E) = U/2 - q.
    """

    a: Axes
    b: Axes
    c: Q
    e: Q
    number_shift: Q

    def record(self, d, extended=True):
        def phases(coeffs, odd):
            return ['off' if not v else 'imaginary' if sign == odd else 'real'
                    for v, sign in zip(coeffs, d)]
        row = {'A': list(map(str, self.a)), 'B': list(map(str, self.b)),
               'sum_field': phases(self.a, 1), 'difference_field': phases(self.b, -1)}
        if extended:
            row['C'] = str(self.c)
            row['E'] = str(self.e)
            row['number_shift'] = str(self.number_shift)
            row['density_sum_field'] = 'off' if not self.c else 'real'
            row['density_difference_field'] = 'off' if not self.e else 'imaginary'
        return row


@dataclass(frozen=True)
class ClassRow:
    """One Kramers symmetry: rejection reasons, or the deterministic witness."""

    index: int
    violations: Tuple[str, ...]
    witness: Optional[UvjWitness]
    legacy: bool = False

    @property
    def d(self):
        return CLASSES[self.index][1]

    @property
    def positive(self):
        return self.witness is not None

    def record(self):
        row = {'c': self.index, 'R': CLASSES[self.index][0], 'd': self.d,
               'violations': self.violations}
        if self.witness is not None:
            row.update(self.witness.record(self.d, extended=not self.legacy))
        return row


def _check(model, index, s, q, r, w):
    """Fail loudly if the deterministic construction ever breaks its contract."""
    d = CLASSES[index][1]
    spin_u = model.u + 2 * (w.c - w.e)
    errors = []
    if w.c < 0 or w.e < 0:
        errors.append('density coefficients must be nonnegative')
    if -2 * (w.c + w.e) != model.v:
        errors.append('-2*(C+E)=V failed')
    if w.number_shift != model.u / 2 + 2 * (w.c - w.e):
        errors.append('number_shift != U/2 + 2*(C-E)')
    if q != max(model.v, min(model.u, -model.v)) or spin_u != model.u - q:
        errors.append('density bias projection failed')
    if abs(r) > 1 or r * s != 4 * spin_u or 4 * abs(spin_u) > s:
        errors.append('spin budget failed')
    if sum(w.b[k] - w.a[k] for k in range(3)) != 2 * spin_u:
        errors.append('sum(B-A)=2*spinU failed')
    for k in range(3):
        if 2 * (w.a[k] + w.b[k]) != model.j[k]:
            errors.append('2*(A+B)=J failed on axis ' + 'xyz'[k])
        if d[k] * w.a[k] < 0 or d[k] * w.b[k] < 0:
            errors.append('spin square sign failed on axis ' + 'xyz'[k])
    if errors:
        raise RuntimeError('internal witness check failed: ' + '; '.join(errors))


def _decide_v2(model, index):
    d = CLASSES[index][1]
    s = sum(sg * j for sg, j in zip(d, model.j))
    violations = []
    if index and model.t_perp:
        violations.append('t_perp must vanish')
    for axis, sg, j in zip('xyz', d, model.j):
        if sg * j < 0:
            violations.append('d{0} * J{0} < 0'.format(axis))
    if model.v > 0:
        violations.append('V > 0')
    if 4 * abs(model.u) > s - 4 * model.v:
        violations.append('4 * |U| > sum(d * J) - 4 * V')
    if violations:
        return ClassRow(index, tuple(violations), None)
    v = model.v
    q = max(v, min(model.u, -v))
    spin_u = model.u - q
    r = 4 * spin_u / s if s else Q(0)
    witness = UvjWitness(tuple((1 - sg * r) * j / 4 for sg, j in zip(d, model.j)),
                         tuple((1 + sg * r) * j / 4 for sg, j in zip(d, model.j)),
                         (-v - q) / 4, (-v + q) / 4, model.u / 2 - q)
    _check(model, index, s, q, r, witness)
    return ClassRow(index, (), witness)


def search(model: UvjModel) -> Tuple[ClassRow, ...]:
    """One row per Kramers symmetry; rejection stays relative to this ansatz.

    V omitted runs the legacy six-square search unchanged; an explicit V,
    including zero, runs the frozen eight-square construction.
    """
    if model.v is None:
        legacy = legacy_search(LegacyModel(model.u, model.j, model.t_perp))
        return tuple(ClassRow(row.index, row.violations,
                              None if row.witness is None else UvjWitness(
                                  row.witness.a, row.witness.b, Q(0), Q(0), model.u / 2),
                              legacy=True)
                     for row in legacy)
    return tuple(_decide_v2(model, index) for index in range(len(CLASSES)))


def report(model: UvjModel) -> Dict[str, Any]:
    """Structured search report; the CLI later fills in the 'lean' field."""
    rows = search(model)
    accepted = [row for row in rows if row.positive]
    data = {'ansatz': V1_ANSATZ if model.v is None else V2_ANSATZ,
            'model': model.record(),
            'status': 'witness' if accepted else 'outside_this_ansatz'}
    if model.v is None:
        data['number_shift'] = str(model.u / 2)
    elif accepted:
        data['number_shift'] = str(accepted[0].witness.number_shift)
    data['lean'] = 'not_run'
    data['classes'] = [row.record() for row in rows]
    if accepted:
        # A local interaction orbit, not a novelty claim: nonidentity layer
        # rotations enter only through admitted classes at zero t_perp.
        data['representative_J'] = [str(abs(j)) for j in model.j]
    return data
