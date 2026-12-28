import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
"""Upper-bound check for a generic-adapter claim: a witness is a list of FULL DEM signatures {detectors, observables}.
Checks (all on the pinned circuit, nothing from the finder trusted):
 (1) every signature is a signature of the circuit's undecomposed DEM (dem_algebra.columns); signatures are distinct;
 (2) algebraic: XOR of detectors over ALL detectors is empty and XOR of observables meets the mask K;
 (3) physical: Stim explains each signature by one circuit fault; the faults are injected with probability 1 into the
     noiseless circuit (noise channels and measurement-flip arguments removed; a measurement flip on a non-reset M/MX is the
     anticommuting Pauli before AND after the measurement, i.e. a pure classical flip); one deterministic sample must fire no detector
     and flip exactly the observables predicted in (2).
usage: generic_upper.py CIRCUIT.stim SHA256 MASK WITNESS.json OUT.json"""
import json, stim
from production_algebra import need, sha
from dem_algebra import columns
NOISE = {'DEPOLARIZE1', 'DEPOLARIZE2', 'X_ERROR', 'Y_ERROR', 'Z_ERROR'}

def check(circuit_path, source_sha, K, witness):
    data = open(circuit_path, 'rb').read(); need(sha(data) == source_sha, 'source hash'); c = stim.Circuit(data.decode()).flattened()
    full = set(columns(c)); sig = [(tuple(sorted(w['detectors'])), sum(1 << b for b in w['observables'])) for w in witness]
    need(len(set(sig)) == len(sig) and all(s in full for s in sig), 'witness signature not in the DEM / repeated')
    acc = set(); ob = 0
    for ds, o in sig: acc ^= set(ds); ob ^= o
    alg = not acc and (ob & K) != 0
    filt = stim.DetectorErrorModel()
    for ds, o in sig:
        filt.append('error', 0.1, [stim.target_relative_detector_id(d) for d in ds] + [stim.target_logical_observable_id(b) for b in range(64) if o >> b & 1])
    expl = c.explain_detector_error_model_errors(dem_filter=filt, reduce_to_one_representative_error=True)
    need(len(expl) == len(sig), 'explain count')
    ins_before = {}; faults = []
    for e in expl:
        loc = e.circuit_error_locations[0]; need(len(loc.stack_frames) == 1, 'flattened circuit'); k = loc.stack_frames[0].instruction_offset
        if loc.flipped_measurement is not None:
            need(not loc.flipped_pauli_product and len(loc.flipped_measurement.observable) == 1, 'measurement flip shape')
            g = loc.flipped_measurement.observable[0].gate_target; q = g.value
            flip = stim.CircuitInstruction('X_ERROR' if g.pauli_type == 'Z' else 'Z_ERROR', [q], [1.0])
            ins_before.setdefault(k, []).append(flip)
            if c[k].name in ('M', 'MX'): ins_before.setdefault(k + 1, []).insert(0, flip)   # undo the state change: a classical flip
            faults.append({'instruction': k, 'gate': c[k].name, 'kind': 'measurement_flip', 'qubit': q, 'tick': loc.tick_offset})
        else:
            for pt in loc.flipped_pauli_product:
                g = pt.gate_target; ins_before.setdefault(k + 1, []).append(stim.CircuitInstruction(g.pauli_type + '_ERROR', [g.value], [1.0]))
            faults.append({'instruction': k, 'gate': c[k].name, 'kind': 'pauli', 'pauli': ' '.join(f'{pt.gate_target.pauli_type}{pt.gate_target.value}' for pt in loc.flipped_pauli_product), 'tick': loc.tick_offset})
    out = stim.Circuit()
    for i, ins in enumerate(c):
        for x in ins_before.get(i, []): out.append(x)
        if ins.name in NOISE: continue
        out.append(stim.CircuitInstruction(ins.name, ins.targets_copy()) if ins.name in ('M', 'MX', 'MR', 'MRX') else ins)
    for x in ins_before.get(len(c), []): out.append(x)
    det, obs = out.compile_detector_sampler().sample(1, separate_observables=True)
    flipped = sum(int(v) << b for b, v in enumerate(obs[0]))
    sim = (not det.any()) and flipped == ob
    return {'status': 'UPPER_BOUND_VERIFIED' if alg and sim else 'REJECTED', 'weight': len(sig), 'source_sha256': source_sha,
            'observable_mask': K, 'algebraic_ok': alg, 'simulation_ok': bool(sim), 'fired_detectors': int(det.sum()),
            'observables_flipped': [b for b in range(c.num_observables) if flipped >> b & 1], 'faults': faults,
            'witness': [{'detectors': list(ds), 'observables': [b for b in range(64) if o >> b & 1]} for ds, o in sig],
            'stim_version': stim.__version__}

if __name__ == '__main__':
    w = json.load(open(sys.argv[4])); w = w['witness'] if isinstance(w, dict) else w   # finder output or a bare list
    r = check(sys.argv[1], sys.argv[2], int(sys.argv[3]), w); json.dump(r, open(sys.argv[5], 'w'), indent=1)
    print(r['status'], 'weight', r['weight'], 'fired', r['fired_detectors'], 'obs', r['observables_flipped'])
