"""Independent detector-error-model builder for Clifford circuits with Pauli noise.

This module does not import Stim. It reads the Stim circuit text format itself
(a fail-closed subset) and derives, for every elementary fault, the set of
detectors and logical observables it flips. Two independent algorithms are run
and must agree component for component:

  forward   Pauli-frame propagation. Every basis fault (X_q or Z_q at one noise
            target, or one measurement-record flip) owns one bit of a frame
            vector. All frames are propagated together, measurements record
            frame bits, detectors XOR records. A channel component (e.g. X_a Z_b
            of DEPOLARIZE2) is the XOR of its basis faults, by GF(2) linearity.
  backward  Detector sensitivity propagation from the end of the circuit to the
            start. It yields the same signatures and also proves that every
            detector and observable is deterministic in the noiseless circuit.

Classical feedback (CX/CY/CZ controlled by a measurement record) is supported: a fault
that flips the record also applies the Pauli.

A signature is an int: bit d (d < num_detectors) is detector d, bit
num_detectors + k is observable k. Columns are the distinct nonzero signatures
of components with nonzero probability, as (sorted detector tuple, observable
mask), the same shape as cert/scripts/dem_algebra.columns().
"""
import hashlib
import math
import re
import sys

import numpy as np

ALIASES = {'CNOT': 'CX', 'ZCX': 'CX', 'ZCY': 'CY', 'ZCZ': 'CZ', 'H_XZ': 'H', 'MZ': 'M',
           'RZ': 'R', 'MRZ': 'MR', 'SQRT_Z': 'S', 'SQRT_Z_DAG': 'S_DAG'}
# Images of X and Z as (x, z) bits, signs dropped.
ONE_QUBIT = {
    'I': ((1, 0), (0, 1)), 'X': ((1, 0), (0, 1)), 'Y': ((1, 0), (0, 1)), 'Z': ((1, 0), (0, 1)),
    'H': ((0, 1), (1, 0)), 'SQRT_Y': ((0, 1), (1, 0)), 'SQRT_Y_DAG': ((0, 1), (1, 0)),
    'S': ((1, 1), (0, 1)), 'S_DAG': ((1, 1), (0, 1)), 'H_XY': ((1, 1), (0, 1)),
    'SQRT_X': ((1, 0), (1, 1)), 'SQRT_X_DAG': ((1, 0), (1, 1)), 'H_YZ': ((1, 0), (1, 1)),
    'C_XYZ': ((1, 1), (1, 0)), 'C_ZYX': ((0, 1), (1, 1)),
}
# Two-qubit images of X_a, Z_a, X_b, Z_b as (xa, za, xb, zb).
TWO_QUBIT = {
    'CX': ((1, 0, 1, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 1, 0, 1)),
    'CZ': ((1, 0, 0, 1), (0, 1, 0, 0), (0, 1, 1, 0), (0, 0, 0, 1)),
    'CY': ((1, 0, 1, 1), (0, 1, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1)),
    'SWAP': ((0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0)),
}
# Classical feedback: CX/CY/CZ with a measurement record as control apply X/Y/Z when the record is 1.
FEEDBACK = {'CX': 'X', 'CY': 'Y', 'CZ': 'Z'}
MEASURE = {'M': 'Z', 'MX': 'X', 'MY': 'Y'}
RESET = {'R': 'Z', 'RX': 'X', 'RY': 'Y'}
MEASURE_RESET = {'MR': 'Z', 'MRX': 'X', 'MRY': 'Y'}
NOISE_1 = {'X_ERROR', 'Y_ERROR', 'Z_ERROR', 'DEPOLARIZE1', 'PAULI_CHANNEL_1'}
NOISE_2 = {'DEPOLARIZE2', 'PAULI_CHANNEL_2'}
IGNORED = {'TICK', 'QUBIT_COORDS', 'SHIFT_COORDS'}
PAULI_BITS = {'I': (0, 0), 'X': (1, 0), 'Y': (1, 1), 'Z': (0, 1)}


class CircuitError(ValueError):
    def __init__(self, msg, gauge=None):
        super().__init__(msg)
        self.gauge = gauge     # for non-deterministic detectors: (detector ids, observable ids)


def need(ok, msg):
    if not ok:
        raise CircuitError(msg)


def inverse_map(images):
    """Inverse of the GF(2) linear map whose basis images are the given rows."""
    n = len(images)
    rows = [[images[j][i] for j in range(n)] + [int(i == k) for k in range(n)] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if rows[r][col])
        rows[col], rows[piv] = rows[piv], rows[col]
        for r in range(n):
            if r != col and rows[r][col]:
                rows[r] = [a ^ b for a, b in zip(rows[r], rows[col])]
    inv = [row[n:] for row in rows]
    return tuple(tuple(inv[i][j] for i in range(n)) for j in range(n))


INVERSE_1 = {k: inverse_map(v) for k, v in ONE_QUBIT.items()}
INVERSE_2 = {k: inverse_map(v) for k, v in TWO_QUBIT.items()}


# ---------------------------------------------------------------- parsing

# NAME[tag](args) targets. Tags are ignored for simulation (as by Stim); parse() can report them.
LINE = re.compile(r'^([A-Za-z][A-Za-z0-9_]*)(\[[^\]]*\])?\s*(?:\(([^)]*)\))?\s*(.*)$')
QUBIT = re.compile(r'^(!?)(\d+)$')
REC = re.compile(r'^rec\[-(\d+)\]$')


def parse_target(token):
    m = QUBIT.match(token)
    if m:
        return ('q', int(m.group(2)), m.group(1) == '!')
    m = REC.match(token)
    if m:
        need(int(m.group(1)) > 0, 'rec[-0] is invalid')
        return ('rec', -int(m.group(1)))
    raise CircuitError('unsupported target: ' + token)


def parse(text, tags=None):
    """Stim circuit text -> flat list of (name, args, targets); REPEAT blocks expanded.
    If a list is given as tags, it receives each instruction's tag ('' if none)."""
    stack = [[]]
    tag_stack = [[]]
    counts = []
    for number, raw in enumerate(text.splitlines(), 1):
        line = raw.split('#', 1)[0].strip()
        if not line:
            continue
        if line == '}':
            need(counts, f'line {number}: unmatched }}')
            body, body_tags = stack.pop(), tag_stack.pop()
            n = counts.pop()
            stack[-1].extend(body * n)
            tag_stack[-1].extend(body_tags * n)
            continue
        m = re.match(r'^REPEAT\s+(\d+)\s*\{$', line, re.I)
        if m:
            need(int(m.group(1)) > 0, f'line {number}: REPEAT 0')
            counts.append(int(m.group(1)))
            stack.append([])
            tag_stack.append([])
            continue
        m = LINE.match(line)
        need(m is not None, f'line {number}: cannot parse {raw!r}')
        name = m.group(1).upper()
        name = ALIASES.get(name, name)
        args = [float(a) for a in m.group(3).split(',')] if m.group(3) and m.group(3).strip() else []
        targets = [parse_target(t) for t in m.group(4).split()]
        stack[-1].append((name, args, targets))
        tag_stack[-1].append(m.group(2) or '')
    need(len(stack) == 1, 'unterminated REPEAT block')
    if tags is not None:
        tags.extend(tag_stack[0])
    return stack[0]


def qubits_of(name, targets):
    need(all(t[0] == 'q' for t in targets), f'{name}: only qubit targets are supported')
    need(name in MEASURE or name in MEASURE_RESET or not any(t[2] for t in targets),
         f'{name}: inverted target outside a measurement')
    return [t[1] for t in targets]


def gate_pairs(name, targets):
    """Target pairs of a two-qubit gate: ('qq', a, b), or ('fb', record offset, qubit) for a
    record-controlled Pauli (CX/CY rec q; CZ rec q or q rec). Sweep bits are not supported."""
    need(len(targets) % 2 == 0, name + ': odd number of targets')
    out = []
    for s, t in zip(targets[::2], targets[1::2]):
        if s[0] == 'q' and t[0] == 'q':
            need(not s[2] and not t[2], name + ': inverted target outside a measurement')
            need(s[1] != t[1], name + ': repeated qubit in pair')
            out.append(('qq', s[1], t[1]))
        elif name in FEEDBACK and s[0] == 'rec' and t[0] == 'q' and not t[2]:
            out.append(('fb', s[1], t[1]))
        elif name == 'CZ' and s[0] == 'q' and t[0] == 'rec' and not s[2]:
            out.append(('fb', t[1], s[1]))
        else:
            raise CircuitError(name + ': unsupported target pair')
    return out


def check_probabilities(name, args):
    need(all(0 <= a <= 1 for a in args), f'{name}: probability outside [0,1]')


def components(name, args):
    """Disjoint components of a noise channel: list of (pauli string, probability)."""
    check_probabilities(name, args)
    if name in ('X_ERROR', 'Y_ERROR', 'Z_ERROR'):
        need(len(args) == 1, name + ' needs one argument')
        return [(name[0], args[0])]
    if name == 'DEPOLARIZE1':
        need(len(args) == 1 and args[0] <= 0.75, 'DEPOLARIZE1 argument')
        return [(p, args[0] / 3) for p in 'XYZ']
    if name == 'PAULI_CHANNEL_1':
        need(len(args) == 3 and sum(args) <= 1, 'PAULI_CHANNEL_1 arguments')
        return list(zip('XYZ', args))
    labels = [a + b for a in 'IXYZ' for b in 'IXYZ'][1:]
    if name == 'DEPOLARIZE2':
        need(len(args) == 1 and args[0] <= 15 / 16, 'DEPOLARIZE2 argument')
        return [(p, args[0] / 15) for p in labels]
    if name == 'PAULI_CHANNEL_2':
        need(len(args) == 15 and sum(args) <= 1, 'PAULI_CHANNEL_2 arguments')
        return list(zip(labels, args))
    raise CircuitError('not a noise channel: ' + name)


def independent_probability(name, args, p):
    """Probability of one component when the channel is written as independent
    mechanisms (the convention of Stim's DEM). Exact for the depolarizing and
    single-Pauli channels; the disjoint value is returned for PAULI_CHANNEL_*."""
    if name == 'DEPOLARIZE1':
        return (1 - math.sqrt(1 - 4 * args[0] / 3)) / 2
    if name == 'DEPOLARIZE2':
        return (1 - (1 - 16 * args[0] / 15) ** 0.125) / 2
    return p


# ---------------------------------------------------------------- model

class Model:
    """Result of building a DEM. mechanisms[i] = (instruction index, name, qubits
    or record index, [(label, disjoint p, independent p, signature)])."""

    def __init__(self, nq, nm, nd, no, mechanisms):
        self.num_qubits, self.num_measurements = nq, nm
        self.num_detectors, self.num_observables = nd, no
        self.mechanisms = mechanisms

    def split(self, sig):
        nd = self.num_detectors
        x, dets = sig & ((1 << nd) - 1), []
        while x:
            low = x & -x
            dets.append(low.bit_length() - 1)
            x ^= low
        return tuple(dets), sig >> nd

    def columns(self):
        out = set()
        for _, _, _, comps in self.mechanisms:
            for _, p, _, sig in comps:
                if p > 0 and sig:
                    out.add(self.split(sig))
        return sorted(out)

    def probabilities(self):
        """Merged independent-mechanism probability per nonzero signature."""
        merged = {}
        for _, _, _, comps in self.mechanisms:
            for _, p, q, sig in comps:
                if p > 0 and sig:
                    r = merged.get(sig, 0.0)
                    merged[sig] = r * (1 - q) + q * (1 - r)
        return {self.split(s): v for s, v in merged.items()}

    def digest(self):
        h = hashlib.sha256()
        for dets, obs in self.columns():
            h.update((' '.join(map(str, dets)) + f' L{obs}\n').encode())
        return h.hexdigest()


def scan(flat):
    """Validate instructions; count qubits/measurements/detectors/observables and
    return the detector and observable record sets (absolute record indices)."""
    nq = nm = 0
    detectors, observables = [], {}
    for name, args, targets in flat:
        if name == 'DETECTOR' or name == 'OBSERVABLE_INCLUDE':
            need(all(t[0] == 'rec' for t in targets), name + ': only rec targets are supported')
            recs = set()
            for t in targets:
                r = nm + t[1]
                need(r >= 0, name + ': record before circuit start')
                recs ^= {r}
            if name == 'DETECTOR':
                detectors.append(recs)
            else:
                need(len(args) == 1 and args[0] == int(args[0]) and args[0] >= 0, 'observable index')
                k = int(args[0])
                observables[k] = observables.get(k, set()) ^ recs
            continue
        if name in IGNORED:
            continue
        known = (ONE_QUBIT, TWO_QUBIT, MEASURE, RESET, MEASURE_RESET, NOISE_1, NOISE_2)
        need(any(name in k for k in known), 'unsupported instruction: ' + name)
        if name in TWO_QUBIT:
            pairs = gate_pairs(name, targets)
            qs = [q for kind, a, b in pairs for q in ((a, b) if kind == 'qq' else (b,))]
            need(all(nm + a >= 0 for kind, a, b in pairs if kind == 'fb'), name + ': record before circuit start')
        else:
            qs = qubits_of(name, targets)
        if qs:
            nq = max(nq, max(qs) + 1)
        if name in NOISE_2:
            need(len(qs) % 2 == 0, name + ': odd number of targets')
            need(all(a != b for a, b in zip(qs[::2], qs[1::2])), name + ': repeated qubit in pair')
        if name in MEASURE or name in MEASURE_RESET:
            need(len(args) <= 1, name + ': at most one argument')
            check_probabilities(name, args)
            nm += len(qs)
        elif name in ONE_QUBIT or name in TWO_QUBIT or name in RESET:
            need(not args, name + ': unexpected arguments')
        else:
            components(name, args)
    no = max(observables) + 1 if observables else 0
    return nq, nm, detectors, [observables.get(k, set()) for k in range(no)]


def apply_linear(images, values):
    """values[i] -> sum_j images[j][i] * values[j] over GF(2) (bitwise ints)."""
    out = [0] * len(values)
    for j, v in enumerate(values):
        if v:
            for i, bit in enumerate(images[j]):
                if bit:
                    out[i] ^= v
    return out


def group_size(name):
    return 2 if name in NOISE_2 or name in TWO_QUBIT else 1


def noise_component_bits(label, qubits):
    """Basis faults (qubit, 'x'|'z') whose product is the Pauli label."""
    out = []
    for q, ch in zip(qubits, label):
        x, z = PAULI_BITS[ch]
        if x:
            out.append((q, 'x'))
        if z:
            out.append((q, 'z'))
    return out


def forward(flat):
    nq, nm, detectors, observables = scan(flat)
    x, z = [0] * nq, [0] * nq
    records = []
    basis = []                 # basis fault descriptors, bit index = position
    pending = []               # mechanisms with basis-bit references
    for index, (name, args, targets) in enumerate(flat):
        if name in IGNORED or name in ('DETECTOR', 'OBSERVABLE_INCLUDE'):
            continue
        if name in TWO_QUBIT:
            images = TWO_QUBIT[name]
            for kind, a, b in gate_pairs(name, targets):
                if kind == 'qq':
                    x[a], z[a], x[b], z[b] = apply_linear(images, [x[a], z[a], x[b], z[b]])
                else:                       # a flipped record flips the applied Pauli
                    flip = records[len(records) + a]
                    if FEEDBACK[name] in 'XY':
                        x[b] ^= flip
                    if FEEDBACK[name] in 'YZ':
                        z[b] ^= flip
            continue
        qs = qubits_of(name, targets)
        if name in ONE_QUBIT:
            images = ONE_QUBIT[name]
            for q in qs:
                x[q], z[q] = apply_linear(images, [x[q], z[q]])
        elif name in RESET:
            for q in qs:
                x[q] = z[q] = 0
        elif name in MEASURE or name in MEASURE_RESET:
            basis_of = MEASURE.get(name) or MEASURE_RESET[name]
            for q in qs:
                value = {'Z': x[q], 'X': z[q], 'Y': x[q] ^ z[q]}[basis_of]
                if args and args[0] > 0:
                    bit = len(basis)
                    basis.append(('flip', len(records)))
                    value ^= 1 << bit
                    pending.append((index, name, len(records), [('FLIP', args[0], args[0], [bit])]))
                records.append(value)
                if name in MEASURE_RESET:
                    x[q] = z[q] = 0
                elif basis_of == 'Z':
                    z[q] = 0
                elif basis_of == 'X':
                    x[q] = 0
                else:
                    # Per frame: Y is a phase on a Y eigenstate; X and Z act alike.
                    x[q], z[q] = x[q] ^ z[q], 0
        else:
            k = group_size(name)
            comps = components(name, args)
            for g in range(0, len(qs), k):
                group = qs[g:g + k]
                bits = {}
                for q in group:
                    for axis in 'xz':
                        bits[(q, axis)] = len(basis)
                        basis.append(('pauli', q, axis))
                        if axis == 'x':
                            x[q] ^= 1 << bits[(q, axis)]
                        else:
                            z[q] ^= 1 << bits[(q, axis)]
                pending.append((index, name, tuple(group),
                                [(label, p, independent_probability(name, args, p),
                                  [bits[b] for b in noise_component_bits(label, group)])
                                 for label, p in comps]))
    need(len(records) == nm, 'record count')
    nd = len(detectors)
    rows = []
    for recs in detectors + observables:
        v = 0
        for r in recs:
            v ^= records[r]
        rows.append(v)
    nbits = len(basis)
    signature = [0] * nbits
    nbytes = (nbits + 7) // 8
    for i, v in enumerate(rows):
        if not v:
            continue
        flags = np.unpackbits(np.frombuffer(v.to_bytes(nbytes, 'little'), np.uint8), bitorder='little')
        for f in np.flatnonzero(flags).tolist():
            signature[f] |= 1 << i
    mechanisms = []
    for index, name, where, comps in pending:
        out = []
        for label, p, q, bits in comps:
            sig = 0
            for b in bits:
                sig ^= signature[b]
            out.append((label, p, q, sig))
        mechanisms.append((index, name, where, out))
    return Model(nq, nm, nd, len(observables), mechanisms)


def backward(flat):
    nq, nm, detectors, observables = scan(flat)
    nd = len(detectors)
    included = [0] * nm        # signature bits of detectors/observables using each record
    for i, recs in enumerate(detectors + observables):
        for r in recs:
            included[r] |= 1 << i
    sx, sz = [0] * nq, [0] * nq     # sx[q]: sensitive to Z_q; sz[q]: sensitive to X_q
    gauge = 0
    m = nm
    mechanisms = []
    for index in range(len(flat) - 1, -1, -1):
        name, args, targets = flat[index]
        if name in IGNORED or name in ('DETECTOR', 'OBSERVABLE_INCLUDE'):
            continue
        if name in TWO_QUBIT:
            images = INVERSE_2[name]
            for kind, a, b in reversed(gate_pairs(name, targets)):
                if kind == 'qq':
                    sx[a], sz[a], sx[b], sz[b] = apply_linear(images, [sx[a], sz[a], sx[b], sz[b]])
                else:   # flipping record m+a applies the Pauli here: add its response to that record
                    pauli = FEEDBACK[name]
                    included[m + a] ^= {'X': sz[b], 'Z': sx[b], 'Y': sx[b] ^ sz[b]}[pauli]
            continue
        qs = qubits_of(name, targets)
        if name in ONE_QUBIT:
            images = INVERSE_1[name]
            for q in reversed(qs):
                sx[q], sz[q] = apply_linear(images, [sx[q], sz[q]])
        elif name in RESET or name in MEASURE or name in MEASURE_RESET:
            axis = RESET.get(name) or MEASURE.get(name) or MEASURE_RESET[name]
            # Response to the reset/measured Pauli P: Z -> sx, X -> sz, Y -> sx^sz.
            response = {'Z': lambda q: sx[q], 'X': lambda q: sz[q], 'Y': lambda q: sx[q] ^ sz[q]}[axis]
            here = []
            for q in reversed(qs):
                if name in RESET or name in MEASURE_RESET:
                    gauge |= response(q)      # P after preparation is trivial
                    sx[q] = sz[q] = 0          # errors before a reset are erased
                if name in RESET:
                    continue
                m -= 1
                gauge |= response(q)          # P after measuring P is trivial
                inc = included[m]
                if axis == 'Z':
                    sx[q] = 0
                    sz[q] ^= inc
                elif axis == 'X':
                    sz[q] = 0
                    sx[q] ^= inc
                else:
                    s = sz[q] ^ inc
                    sx[q] = sz[q] = s
                if args and args[0] > 0:
                    here.append((index, name, m, [('FLIP', args[0], args[0], inc)]))
            mechanisms.extend(here)
        else:
            k = group_size(name)
            comps = components(name, args)
            groups = [tuple(qs[g:g + k]) for g in range(0, len(qs), k)]
            here = []
            for group in reversed(groups):
                out = []
                for label, p in comps:
                    sig = 0
                    for q, axis in noise_component_bits(label, group):
                        sig ^= sz[q] if axis == 'x' else sx[q]
                    out.append((label, p, independent_probability(name, args, p), sig))
                here.append((index, name, group, out))
            mechanisms.extend(here)
    need(m == 0, 'record count')
    for q in range(nq):
        gauge |= sx[q]                  # implicit |0> preparation at circuit start
    if gauge:
        bad = [i for i in range(nd + len(observables)) if gauge >> i & 1]
        names = [f'D{i}' if i < nd else f'L{i - nd}' for i in bad[:10]]
        raise CircuitError('non-deterministic detectors/observables: ' + ' '.join(names),
                           gauge=([i for i in bad if i < nd], [i - nd for i in bad if i >= nd]))
    mechanisms.reverse()
    return Model(nq, nm, nd, len(observables), mechanisms)


def build(text):
    """Parse, run both algorithms, require identical component signatures."""
    return build_flat(parse(text))


def build_flat(flat):
    f = forward(flat)
    b = backward(flat)
    need(len(f.mechanisms) == len(b.mechanisms), 'forward/backward mechanism count differs')
    for mf, mb in zip(f.mechanisms, b.mechanisms):
        need(mf[:3] == mb[:3] and [c[:3] for c in mf[3]] == [c[:3] for c in mb[3]],
             'forward/backward mechanism layout differs')
        need([c[3] for c in mf[3]] == [c[3] for c in mb[3]],
             f'forward/backward signatures differ at instruction {mf[0]} ({mf[1]})')
    return f


def build_file(path):
    with open(path) as handle:
        return build(handle.read())


def columns(path):
    """Drop-in for cert/scripts/dem_algebra.columns() on a circuit file."""
    return build_file(path).columns()


if __name__ == '__main__':
    import json
    for path in sys.argv[1:]:
        model = build_file(path)
        print(json.dumps({'circuit': path, 'qubits': model.num_qubits, 'measurements': model.num_measurements,
                          'detectors': model.num_detectors, 'observables': model.num_observables,
                          'mechanisms': len(model.mechanisms), 'columns': len(model.columns()),
                          'columns_sha256': model.digest()}))
