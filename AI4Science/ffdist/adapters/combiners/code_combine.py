#!/usr/bin/env python3
"""Trusted combiner for a Lean-checked stabilizer-code distance run.

Supports both stored-trace mode and streaming mode (`stream: true`). Prints one
JSON line and exits 0 iff status is CODE_LOWER_BOUND_VERIFIED. Reads only
OUT/FREEZE.json, OUT/RESULTS.jsonl, the pinned files, and (when stored) the
traces, enforcing rules C0-C7:
  C0  every FREEZE path (instance, cert, order, symmetry, producer input, both
      binaries, driver, combiner, every per-root prepass file) re-hashes to its
      FREEZE sha, and this combiner is the pinned one;
  C1  the claim binds: FREEZE claim.instance_sha256 = the pinned instance's sha;
      claim.lower = W + 1. Only MODE 'full' (Q9) gives CODE_LOWER_BOUND_VERIFIED;
      a one-sided CSS run (X / Z) gives at most SIDE_VERIFIED;
  C2  exactly one plan line, exit 0, PLAN_VERIFIED, with argv built from the
      pinned paths; its mode, W, and root count R match FREEZE;
  C3  the roots are partitioned cleanly across root-range units and/or split
      task-range units tiling [0, tasks[root]) in order, with prepass files
      prepass.0 .. prepass.(R-1) matching PREDIR/l1_pre_rootIII.bin;
  C4  every unit has an accepted line with exit 0, matching pinned argv, and
      consistent ROOT_VERIFIED / L1_VERIFIED stdout records;
  C5  no line of the run exited 2 (REJECTED); exit-3 lines (INFRA) are allowed
      only for a unit that also has an accepted line;
  C6  stored traces re-hash to trace_sha256; in streaming mode (C6s) the
      accepted line records stream = true and no trace file is stored;
  C7  the producer exit code of the accepted line is 0 (diagnostic).
By Code/ExecSpec.lean Q9 (proved), C2 + C4 give PauliDistGt W: d >= W + 1.
usage: code_combine.py OUT"""
import sys, os, json, hashlib


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        while b := f.read(1 << 22): h.update(b)
    return h.hexdigest()


def combine(out):
    out = os.path.abspath(out)
    def bad(why): return {'status': 'NOT_VERIFIED', 'why': why}
    try:
        fz = json.load(open(out + '/FREEZE.json'))
    except Exception as e:
        return bad(f'C0: no FREEZE ({e})')
    P, S = fz['paths'], fz['sha256']
    for k, p in P.items():
        try:
            if sha(p) != S[k]: return bad(f'C0: {k} changed since FREEZE')
        except OSError: return bad(f'C0: {k} missing')
    if os.path.abspath(__file__) != os.path.abspath(P['combiner']) and sha(__file__) != S['combiner']:
        return bad('C0: this combiner is not the pinned one')
    cl = fz.get('claim') or {}
    W, mode = fz['W'], fz['mode']
    if cl.get('instance_sha256') != S['inst']: return bad('C1: instance sha != the claim')
    if cl.get('lower') != W + 1: return bad('C1: W + 1 != the claimed lower bound')
    if mode not in ('full', 'X', 'Z'): return bad('C1: mode')
    try:
        L = [json.loads(l) for l in open(out + '/RESULTS.jsonl')]
    except Exception as e:
        return bad(f'C2: no RESULTS ({e})')
    plans = [x for x in L if x.get('kind') == 'plan']
    if len(plans) != 1: return bad(f'C2: {len(plans)} plan lines')
    p0 = plans[0]
    plan_argv = [P['codecheck'], '--plan', P['inst'], P['cert'], P['order'], P['symw'], mode, str(W)]
    if p0.get('rc_checker') != 0 or p0.get('argv_checker') != plan_argv: return bad('C2: plan line (argv / exit)')
    try: pj = json.loads(p0['checker_stdout'])
    except Exception: return bad('C2: plan stdout')
    if pj.get('status') != 'PLAN_VERIFIED' or pj.get('W') != W or pj.get('mode') != mode: return bad('C2: plan verdict')
    units = fz['units']; R = fz['roots']
    if pj.get('roots') != R: return bad('C3: plan root count != FREEZE roots')
    if not isinstance(fz.get('tasks'), list) or len(fz['tasks']) != R: return bad('C3: FREEZE tasks length != roots')
    pre_keys = sorted(k for k in P if k.startswith('prepass.'))
    if pre_keys != sorted(f'prepass.{i}' for i in range(R)): return bad('C3: prepass pins are not exactly roots 0..R-1')
    tunits = fz.get('task_units') or []
    if R == 0: return bad('C3: no roots')
    cover = [0] * R
    prev = -1
    for u in units:
        if not (isinstance(u, list) and len(u) == 2): return bad('C3: unit shape')
        a, b = u
        if not (0 <= a < b <= R) or a <= prev: return bad('C3: root-range units not increasing / in range')
        prev = b - 1
        for i in range(a, b): cover[i] += 1
    split = {}
    for u in tunits:
        if not (isinstance(u, list) and len(u) == 3): return bad('C3: task unit shape')
        i, A, B = u
        if not (0 <= i < R and 0 <= A < B <= fz['tasks'][i]): return bad('C3: task unit range')
        split.setdefault(i, []).append((A, B))
    for i, rs in split.items():
        if rs != sorted(rs): return bad(f'C3: task units of root {i} not in order')
        pos = 0
        for A, B in rs:
            if A != pos: return bad(f'C3: task units of root {i} do not tile its tasks')
            pos = B
        if pos != fz['tasks'][i]: return bad(f'C3: task units of root {i} do not cover its tasks')
        cover[i] += 1
    if any(c != 1 for c in cover): return bad('C3: roots not covered exactly once')
    predir = os.path.dirname(P['prepass.0'])
    for i in range(R):
        if P[f'prepass.{i}'] != f'{predir}/l1_pre_root{i:03d}.bin': return bad(f'C3: prepass pin {i} is not the file codecheck reads')
    lines = [x for x in L if x.get('kind') == 'L1m']
    tlines = [x for x in L if x.get('kind') == 'L1t']
    if any(x.get('rc_checker') == 2 for x in lines + tlines): return bad('C5: a unit was REJECTED')
    if any(x.get('kind') not in ('plan', 'L1m', 'L1t') for x in L): return bad('C5: unknown result line kind')
    tr_dir = out + '/traces'
    stream = fz.get('stream') is True
    nodes = 0; nbytes = 0
    for a, b in units:
        argv = [P['codecheck'], '--l1sm', P['inst'], P['order'], P['symw'], mode, str(W), str(a), str(b), predir]
        acc = [x for x in lines if x.get('from') == a and x.get('to') == b and x.get('rc_checker') == 0]
        if not acc: return bad(f'C4: unit [{a},{b}) has no accepted line')
        x = acc[0]
        if x.get('argv_checker') != argv: return bad(f'C4: unit [{a},{b}) argv')
        so = x.get('checker_stdout') or []
        if len(so) != (b - a) + 1: return bad(f'C4: unit [{a},{b}) stdout length')
        for i in range(a, b):
            try: r = json.loads(so[i - a])
            except Exception: return bad(f'C4: root {i} line')
            if r.get('status') != 'ROOT_VERIFIED' or r.get('root_position') != i or r.get('cuts') != fz['tasks'][i]:
                return bad(f'C4: root {i} not verified')
        try: s = json.loads(so[-1])
        except Exception: return bad(f'C4: unit [{a},{b}) summary')
        if not (s.get('status') == 'L1_VERIFIED' and s.get('from') == a and s.get('to') == b and s.get('roots') == b - a
                and s.get('W') == W and s.get('mode') == mode): return bad(f'C4: unit [{a},{b}) summary')
        if stream:
            if x.get('stream') is not True: return bad(f'C6s: unit [{a},{b}) is not a stream line')
        else:
            tf = x.get('trace_file', '')
            if os.path.dirname(os.path.abspath(tf)) != tr_dir: return bad(f'C6: unit [{a},{b}) trace outside the run')
            try:
                if sha(tf) != x.get('trace_sha256'): return bad(f'C6: unit [{a},{b}) trace changed')
            except OSError: return bad(f'C6: unit [{a},{b}) trace missing')
        if x.get('rc_producer') != 0: return bad(f'C7: unit [{a},{b}) producer exit {x.get("rc_producer")}')
        nodes += x.get('task_nodes', 0); nbytes += x.get('trace_bytes', 0)
    for i, A, B in tunits:
        argv = [P['codecheck'], '--l1s', P['inst'], P['order'], P['symw'], mode, str(W), str(i), P[f'prepass.{i}'], str(A), str(B)]
        acc = [x for x in tlines if x.get('root') == i and x.get('from') == A and x.get('to') == B and x.get('rc_checker') == 0]
        if not acc: return bad(f'C4t: task unit root {i} [{A},{B}) has no accepted line')
        x = acc[0]
        if x.get('argv_checker') != argv: return bad(f'C4t: task unit root {i} [{A},{B}) argv')
        so = x.get('checker_stdout') or []
        if len(so) != 1: return bad(f'C4t: task unit root {i} [{A},{B}) stdout length')
        try: s = json.loads(so[0])
        except Exception: return bad(f'C4t: task unit root {i} [{A},{B}) summary')
        if not (s.get('status') == 'L1_VERIFIED' and s.get('root_position') == i and s.get('cuts') == fz['tasks'][i]
                and s.get('from') == A and s.get('to') == B and s.get('W') == W and s.get('mode') == mode):
            return bad(f'C4t: task unit root {i} [{A},{B}) summary')
        if stream:
            if x.get('stream') is not True: return bad(f'C6s: task unit root {i} [{A},{B}) is not a stream line')
        else:
            tf = x.get('trace_file', '')
            if os.path.dirname(os.path.abspath(tf)) != tr_dir: return bad(f'C6: task unit root {i} [{A},{B}) trace outside the run')
            try:
                if sha(tf) != x.get('trace_sha256'): return bad(f'C6: task unit root {i} [{A},{B}) trace changed')
            except OSError: return bad(f'C6: task unit root {i} [{A},{B}) trace missing')
        if x.get('rc_producer') != 0: return bad(f'C7: task unit root {i} [{A},{B}) producer exit')
        nodes += x.get('task_nodes', 0); nbytes += x.get('trace_bytes', 0)
    if mode != 'full':
        return {'status': 'SIDE_VERIFIED', 'why': f"one CSS side ({mode}): column distance >= {W + 1}; NOT a Pauli-distance claim",
                'code': cl.get('code'), 'instance_sha256': S['inst'], 'W': W, 'mode': mode}
    return {'status': 'CODE_LOWER_BOUND_VERIFIED', 'why': f"Pauli distance >= {W + 1}", 'code': cl.get('code'),
            'instance_sha256': S['inst'], 'W': W, 'mode': mode, 'roots': R, 'units': len(units), 'task_units': len(tunits), 'task_nodes': nodes,
            'trace_bytes': nbytes, 'checker_sha256': S['codecheck'],
            'producer_sha256': S['g1serve'] if fz.get('producer') == 'gpu' else S['e1q'], 'record': 'L-lean-stream' if stream else 'L-lean'}


if __name__ == '__main__':
    r = combine(sys.argv[1])
    print(json.dumps(r))
    sys.exit(0 if r['status'] == 'CODE_LOWER_BOUND_VERIFIED' else 1)
