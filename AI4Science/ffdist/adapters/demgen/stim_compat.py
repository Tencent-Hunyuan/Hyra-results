"""The small part of Stim's Python API that the certificate adapters use, implemented
on demgen. Lets the reviewed adapter code run unchanged with Stim removed from
the trust base (see checker/backends/demgen/stim.py).

Covered: Circuit(text) / Circuit.from_file, flattened(), num_qubits,
num_measurements, num_detectors, num_observables, copy(), append(name, targets,
arg), detector_error_model(decompose_errors=False, ...), target_rec(k). Instruction
targets expose is_qubit_target, is_measurement_record_target,
is_inverted_result_target and value; DEM instructions expose type, args_copy()
and targets_copy() with is_relative_detector_id(), is_logical_observable_id(), val.
Anything else raises AttributeError, so an adapter cannot silently depend on
Stim behaviour that is not reimplemented here.
"""
import hashlib
from pathlib import Path

import demgen

__version__ = 'demgen-' + hashlib.sha256(Path(demgen.__file__).read_bytes()).hexdigest()[:16]


UNFUSED = {'DETECTOR', 'OBSERVABLE_INCLUDE', 'TICK', 'QUBIT_COORDS'}


class GateTarget:
    __slots__ = ('kind', 'value', 'is_inverted_result_target')

    def __init__(self, target):
        self.kind = target[0]
        self.value = target[1]
        self.is_inverted_result_target = target[0] == 'q' and target[2]

    @property
    def is_qubit_target(self):
        return self.kind == 'q'

    @property
    def is_measurement_record_target(self):
        return self.kind == 'rec'

    def raw(self):
        return ('q', self.value, self.is_inverted_result_target) if self.kind == 'q' else ('rec', self.value)


def target_rec(k):
    demgen.need(isinstance(k, int) and k < 0, 'target_rec needs a negative offset')
    return GateTarget(('rec', k))


class CircuitInstruction:
    __slots__ = ('name', '_args', '_targets')

    def __init__(self, name, args, targets):
        self.name, self._args, self._targets = name, list(args), list(targets)

    def gate_args_copy(self):
        return list(self._args)

    def targets_copy(self):
        return [GateTarget(t) for t in self._targets]


class DemTarget:
    __slots__ = ('val', '_detector')

    def __init__(self, val, detector):
        self.val, self._detector = val, detector

    def is_relative_detector_id(self):     # methods in Stim, unlike GateTarget's properties
        return self._detector

    def is_logical_observable_id(self):
        return not self._detector


class DemInstruction:
    __slots__ = ('type', '_p', '_targets')

    def __init__(self, p, targets):
        self.type, self._p, self._targets = 'error', p, targets

    def args_copy(self):
        return [self._p]

    def targets_copy(self):
        return list(self._targets)


class DetectorErrorModel:
    def __init__(self, model):
        self._errors = []
        for (dets, obs), p in sorted(model.probabilities().items()):
            targets = [DemTarget(d, True) for d in dets]
            targets += [DemTarget(k, False) for k in range(obs.bit_length()) if obs >> k & 1]
            self._errors.append(DemInstruction(p, targets))

    def flattened(self):
        return list(self._errors)

    @property
    def num_errors(self):
        return len(self._errors)


class Circuit:
    def __init__(self, text=''):
        self._tags = []
        self._flat = demgen.parse(text, self._tags)
        self._counts = None

    @classmethod
    def from_file(cls, path):
        return cls(Path(path).read_text())

    def _scan(self):
        # Recomputed lazily after append(), so building a circuit is not quadratic.
        if self._counts is None:
            nq, nm, detectors, observables = demgen.scan(self._flat)
            coords = [t[1] for name, _, ts in self._flat if name == 'QUBIT_COORDS' for t in ts if t[0] == 'q']
            self._counts = (max([nq] + [q + 1 for q in coords]), nm, len(detectors), len(observables))
        return self._counts

    num_qubits = property(lambda self: self._scan()[0])
    num_measurements = property(lambda self: self._scan()[1])
    num_detectors = property(lambda self: self._scan()[2])
    num_observables = property(lambda self: self._scan()[3])

    def flattened(self):
        """Like Stim: adjacent instructions with equal name, arguments and tag are fused (so
        instruction indices match Stim's), except annotations; SHIFT_COORDS is dropped."""
        out, last, shift = [], None, []
        for ins, tag in zip(self._flat, self._tags):
            name, args, targets = ins
            if name == 'SHIFT_COORDS':      # folded into later coordinates, as Stim's flattened() does
                shift = [a + b for a, b in zip(shift + [0.0] * len(args), args + [0.0] * len(shift))]
                continue
            if name in ('DETECTOR', 'QUBIT_COORDS') and shift:
                args = [a + (shift[i] if i < len(shift) else 0.0) for i, a in enumerate(args)]
            key = (name, args, tag)
            if out and key == last and name not in UNFUSED:
                out[-1]._targets.extend(targets)
            else:
                out.append(CircuitInstruction(name, args, targets))
            last = key
        return out

    def copy(self):
        other = Circuit.__new__(Circuit)
        other._flat = list(self._flat)
        other._tags = list(self._tags)
        other._counts = self._counts
        return other

    def append(self, name, targets, arg=None):
        args = [] if arg is None else list(arg) if isinstance(arg, (list, tuple)) else [arg]
        raw = [t.raw() if isinstance(t, GateTarget) else ('q', int(t), False) for t in targets]
        self._flat.append((demgen.ALIASES.get(name.upper(), name.upper()), [float(a) for a in args], raw))
        self._tags.append('')
        self._counts = None

    def detector_error_model(self, decompose_errors=False, flatten_loops=True,
                             approximate_disjoint_errors=False, **unsupported):
        demgen.need(not decompose_errors and not unsupported, 'only undecomposed DEMs are reimplemented')
        demgen.need(approximate_disjoint_errors or not any(n.startswith('PAULI_CHANNEL') for n, _, _ in self._flat),
                    'PAULI_CHANNEL_* needs approximate_disjoint_errors (as in Stim)')
        return DetectorErrorModel(demgen.build_flat(self._flat))
