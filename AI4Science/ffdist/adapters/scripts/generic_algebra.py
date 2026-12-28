import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
"""Generic (memory-free) certificate adapter, v1.1 (v1.1: target checks and SOURCES sha in claim).

Claim: for the pinned Stim circuit C (sha256), a detector selection S (a rule computed here from C alone), an observable
mask K and a cap W: there is NO set of at most W fault events of C whose combined effect fires no detector of C and flips at
least one observable in K. Fault events are the elementary outcomes of C's noise channels; each produces one DEM signature
(Stim, undecomposed, approximate_disjoint_errors=False), so a set of t events produces at most t signatures.

Reduction checked here (all steps explicit, no producer input):
 1. Gate/noise alphabet allowlist; every detector/observable deterministic (Stim's DEM builder refuses otherwise).
 2. Full DEM signatures (dem_algebra.columns, shared with the frozen production path).
 3. Projection: signature (D, O) -> (D cap S, O & K), renumbered; zero images dropped; identical images merged.
    Soundness: if events e_1..e_t have XOR of detectors = 0 and XOR of observables meeting K, their images XOR to zero on S
    and to the same nonzero K-part; images that coincide cancel in pairs (equal images carry equal K-parts), so a set of
    <= t distinct merged columns with H x = 0, L x != 0 remains. Dropped zero images contribute nothing. Hence a lower bound
    for (H, L) transfers to C for ANY selection S (S = all detectors needs no projection argument at all).
 4. Non-vacuity: rank([H; L]) > rank(H), i.e. some K-observable is not implied by the selected detectors.
 5. Trivial symmetry group: every merged column is its own orbit root (orbit_system with no permutations).
Record-controlled CX/CZ (classical Pauli feedback) are allowed: Stim propagates flipped records through them (a flipped record
flips whether the Pauli is applied); sweep bits are rejected. Selections: 'all'; 'Z' / 'X' = detectors whose records are all from Z-basis (M, MR) / X-basis (MX, MRX) measurements
(mixed detectors are rejected in these modes). The selection is a syntactic rule; soundness does not depend on its meaning.
"""
from collections import Counter
import json, stim
from production_algebra import need, sha, pivots, orbit_system
from dem_algebra import columns

GATES = {'R', 'RX', 'MR', 'MRX', 'M', 'MX', 'CX', 'CZ', 'H', 'I', 'TICK', 'DETECTOR', 'OBSERVABLE_INCLUDE', 'QUBIT_COORDS',
         'SHIFT_COORDS'}
NOISE = {'DEPOLARIZE1': 3, 'DEPOLARIZE2': 15, 'X_ERROR': 1, 'Y_ERROR': 1, 'Z_ERROR': 1}
MEAS = {'M': 'Z', 'MR': 'Z', 'MX': 'X', 'MRX': 'X'}

def scan(circuit):
    """Alphabet check, noise census, and the record basis of every detector (None if mixed/empty)."""
    rec = []; kinds = []; noise = Counter(); probs = Counter(); outcomes = 0; feedback = Counter()
    for ins in circuit.flattened():
        name = ins.name; targets = ins.targets_copy(); args = ins.gate_args_copy()
        if name in NOISE:
            need(len(args) == 1 and 0 < args[0] < 0.5 and all(t.is_qubit_target for t in targets), 'noise arguments: ' + name)
            arity = 2 if name == 'DEPOLARIZE2' else 1; need(len(targets) % arity == 0, 'unpaired channel')
            noise[name] += len(targets) // arity; probs[f'{name}({args[0]})'] += len(targets) // arity
            outcomes += len(targets) // arity * NOISE[name]
        elif name in MEAS:
            need(len(args) == 0 or (len(args) == 1 and 0 < args[0] < 0.5), 'measurement noise argument')
            for t in targets:
                need(t.is_qubit_target and not t.is_inverted_result_target, 'measurement target'); rec.append(MEAS[name])
            if args: noise[name + '(p)'] += len(targets); probs[f'{name}({args[0]})'] += len(targets); outcomes += len(targets)
        elif name == 'DETECTOR':
            terms = set()
            for t in targets:
                need(t.is_measurement_record_target, 'nonrecord detector'); i = len(rec) + t.value
                need(0 <= i < len(rec), 'bad detector reference'); terms ^= {i}
            b = {rec[i] for i in terms}; kinds.append(next(iter(b)) if len(b) == 1 else None)   # None: empty or mixed
        elif name == 'OBSERVABLE_INCLUDE':
            need(all(t.is_measurement_record_target for t in targets), 'observable must reference records only')
        elif name in ('CX', 'CZ'):   # pairs (control, target); control may be a measurement record (classical feedback)
            need(not args and len(targets) % 2 == 0, name + ' arguments')
            for c_, t_ in zip(targets[::2], targets[1::2]):
                need(t_.is_qubit_target and not t_.is_inverted_result_target, name + ' target must be a qubit')
                if c_.is_measurement_record_target:
                    need(0 <= len(rec) + c_.value < len(rec), 'bad feedback record'); feedback[name] += 1
                else: need(c_.is_qubit_target and not c_.is_inverted_result_target, name + ' control must be a qubit or a record (no sweep bits)')
        elif name in ('H', 'I', 'R', 'RX'):
            need(not args and all(t.is_qubit_target and not t.is_inverted_result_target for t in targets), name + ' targets must be qubits')
        else:
            need(name in GATES, 'unsupported instruction: ' + name)
    need(len(rec) == circuit.num_measurements and len(kinds) == circuit.num_detectors, 'record/detector count')
    return kinds, {'noise_locations': dict(noise), 'noise_by_probability': dict(probs), 'elementary_noise_outcomes': outcomes,
                   'record_feedback_gates': dict(feedback)}

def derive(spec, cap):
    """spec: {'label','source','source_sha256','select','observable_mask'} (from the family's SOURCES.json)."""
    need(set(spec) >= {'label', 'source', 'source_sha256', 'select', 'observable_mask', 'sources_sha256'}, 'spec fields (sources_sha256 is set by load_spec)')
    need(spec['select'] in ('all', 'Z', 'X') and isinstance(cap, int) and 1 <= cap < 255, 'invalid claim')
    data = open(spec['source'], 'rb').read(); need(sha(data) == spec['source_sha256'], 'source hash mismatch')
    circuit = stim.Circuit(data.decode()); kinds, census = scan(circuit)
    no = circuit.num_observables; K = int(spec['observable_mask']); need(1 <= no <= 64 and 0 < K < (1 << no), 'observable mask')
    sel = list(range(circuit.num_detectors)) if spec['select'] == 'all' else [i for i, k in enumerate(kinds) if k == spec['select']]
    if spec['select'] != 'all': need(all(k is not None for k in kinds), 'mixed/empty detector under a basis selection')
    need(len(sel) >= 1, 'empty selection'); remap = {old: new for new, old in enumerate(sel)}
    full = columns(circuit); proj = set()
    for ds, o in full:
        img = (tuple(remap[d] for d in ds if d in remap), o & K)
        if img[0] or img[1]: proj.add(img)
    cols = sorted(proj); nd = len(sel); nc = len(cols); kbits = [b for b in range(no) if K >> b & 1]
    need(nd < 65536 and nc >= 1, 'kernel limits')
    H = [0] * nd; L = [0] * len(kbits); lines = []
    for j, (ds, o) in enumerate(cols):
        for d in ds: H[d] |= 1 << j
        packed = 0
        for r, b in enumerate(kbits):
            if o >> b & 1: L[r] |= 1 << j; packed |= 1 << r
        lines.append(f'{packed} {len(ds)} ' + ' '.join(map(str, ds)))
    hp = pivots(H); hlp = pivots(H + L); need(len(hlp) > len(hp), 'vacuous claim: K-observables lie in the detector span')
    matrix = (f'{nd} {len(kbits)} {nc}\n' + '\n'.join(lines) + '\n').encode()
    keys, roots = orbit_system(nc, []); need(roots == list(range(nc)), 'trivial group roots')
    order = (f'{nc} {len(roots)}\n' + ' '.join(map(str, keys)) + '\n' + ' '.join(map(str, roots)) + '\n').encode()
    claim = {'format': 'circuit-distance-root/2', 'adapter': 'generic/1.1', 'sector': spec['label'], 'cap': cap, 'sources_sha256': spec['sources_sha256'],
             'source_sha256': spec['source_sha256'], 'select': spec['select'], 'observable_mask': K,
             'matrix_sha256': sha(matrix), 'order_sha256': sha(order), 'symmetry_order': 1, 'roots': roots}
    claim['claim_token'] = sha(json.dumps(claim, sort_keys=True, separators=(',', ':')).encode())
    evidence = {'detectors_total': circuit.num_detectors, 'detectors_selected': nd, 'observables': no, 'observable_bits': kbits,
                'full_signatures': len(full), 'merged_columns': nc, 'rank_H': len(hp), 'rank_HL': len(hlp),
                'max_column_weight': max(len(ds) for ds, _ in cols), 'group_order': 1, 'orbit_count': nc,
                'stim_version': stim.__version__, **census}
    return matrix, order, claim, evidence

if __name__ == '__main__':   # inspect a spec: generic_algebra.py SOURCES.json LABEL CAP
    specs = json.load(open(sys.argv[1])); spec = [s for s in specs['sectors'] if s['label'] == sys.argv[2]][0]
    import os; spec = dict(spec, source=os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])), spec['source']), sources_sha256=sha(open(sys.argv[1], 'rb').read()))
    m, o, c, e = derive(spec, int(sys.argv[3])); print(json.dumps({k: v for k, v in c.items() if k != 'roots'}), json.dumps(e))
