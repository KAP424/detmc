"""Construct witnesses with rationals. No floating point or numerical optimizer here."""

from dataclasses import dataclass
from fractions import Fraction as Q
import json
from typing import Optional, Tuple


# Order matches DQMC.Rung.d. In each class d is the parity of the spin difference.
CLASSES = (
    ('X ⊗ iY', (1, 1, 1)),
    ('iY ⊗ Z', (1, -1, -1)),
    ('iY ⊗ I', (-1, 1, -1)),
    ('iY ⊗ X', (-1, -1, 1)),
)
Axes = Tuple[Q, Q, Q]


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
class Model:
    """U times double occupancy, XYZ exchange and real interlayer hopping."""

    u: Q
    j: Axes
    t_perp: Q = Q(0)

    def __post_init__(self):
        if not isinstance(self.j, (tuple, list)) or len(self.j) != 3:
            raise ValueError('J must have three entries in x, y, z order')
        object.__setattr__(self, 'u', _rational(self.u))
        object.__setattr__(self, 'j', tuple(map(_rational, self.j)))
        object.__setattr__(self, 't_perp', _rational(self.t_perp))

    @classmethod
    def from_json(cls, text):
        obj = json.loads(text, object_pairs_hook=_object, parse_float=str)
        if (not isinstance(obj, dict) or not {'U', 'J'} <= set(obj)
                or set(obj) - {'U', 'J', 't_perp'}):
            raise ValueError('Expected a JSON object with U, J and optional t_perp only')
        j = obj['J']
        return cls(obj['U'], j if isinstance(j, list) else [j] * 3, obj.get('t_perp', 0))

    def record(self):
        return {'U': str(self.u), 'J': list(map(str, self.j)), 't_perp': str(self.t_perp)}


@dataclass(frozen=True)
class Witness:
    # These are SIGNED coefficients in +A S_sum² -B S_diff².
    a: Axes
    b: Axes

    def record(self, d):
        def phases(coeffs, odd):
            return ['off' if not v else 'imaginary' if sign == odd else 'real'
                    for v, sign in zip(coeffs, d)]
        return {'A': list(map(str, self.a)), 'B': list(map(str, self.b)),
                'sum_field': phases(self.a, 1), 'difference_field': phases(self.b, -1)}


@dataclass(frozen=True)
class Decision:
    index: int
    violations: Tuple[str, ...]
    witness: Optional[Witness]

    @property
    def d(self):
        return CLASSES[self.index][1]

    def record(self):
        row = {'c': self.index, 'R': CLASSES[self.index][0], 'd': self.d,
               'violations': self.violations}
        if self.witness is not None:
            row.update(self.witness.record(self.d))
        return row


def _decide(model, index):
    d = CLASSES[index][1]
    budget = sum(s * j for s, j in zip(d, model.j))
    violations = []
    if index and model.t_perp:
        violations.append('t_perp must vanish')
    for axis, s, j in zip('xyz', d, model.j):
        if s * j < 0:
            violations.append('d{0} * J{0} < 0'.format(axis))
    if 4 * abs(model.u) > budget:
        violations.append('4 * |U| > sum(d * J)')
    if violations:
        return Decision(index, tuple(violations), None)
    # The common bias realizes any point of this cone, including its boundary.
    r = 4 * model.u / budget if budget else Q(0)
    a = tuple((1 - s * r) * j / 4 for s, j in zip(d, model.j))
    b = tuple((1 + s * r) * j / 4 for s, j in zip(d, model.j))
    return Decision(index, (), Witness(a, b))


def search(model: Model) -> Tuple[Decision, ...]:
    """One representative per admissible symmetry; rejection is ansatz-relative."""
    return tuple(_decide(model, i) for i in range(len(CLASSES)))
