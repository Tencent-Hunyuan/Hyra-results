#!/usr/bin/env python3
"""TRUSTED combiner of the two-gross streamed rerun. Reads only OUTDIR/FREEZE.json and
OUTDIR/RESULTS.jsonl. It believes the checker's JSON verdicts and nothing the driver or producers say.
usage: twogross_combine.py OUTDIR [--expect-checker SHA]      prints one JSON verdict; exit 0 iff VERIFIED

VERIFIED (the frozen X7: F.DistGt W, i.e. circuit distance >= W + 1 for the pinned circuit) iff all of:
 G0  every file at a FREEZE path re-hashes (here, now) to its FREEZE sha256; every result line carries the FREEZE shas
     and the frozen W in its argv;
 G1  one plan: the plan unit is VERIFIED (planOK + transferOK, `--full`), with the frozen COMMON, F and transfer;
 G2  every L1/L2 line runs that same checker on that same COMMON argv (8 arguments, W included);
 G3  per root i < plan.roots: every L1 line of root i names root i's ONE frozen prepass file (so all its tasks are
     checked against the cuts of the same verified prepass); these lines all report the same verified cut count C_i,
     and their intervals [from, to) are disjoint and cover exactly [0, C_i): exactly one accepted task per cut;
 G4  the VERIFIED L2 lines all report pairs = plan.list * plan.group, and their intervals cover exactly [0, pairs);
 G5  no line anywhere is REJECTED (failure policy rule 2), and a unit counts only through its last attempt, which
     is attempt 1, or attempt 2 with a cause file whose UTC timestamp precedes the rerun (rules 3, 8)."""
import hashlib, json, sys
from pathlib import Path


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()


def main(argv):
    out = Path(argv[1]); fz = json.loads((out / 'FREEZE.json').read_text())
    S, P, W = fz['sha256'], fz['paths'], fz['W']
    try:
        now = {k: sha(P[k]) for k in S}
    except OSError as e:
        return verdict(False, f'G0: cannot re-hash a FREEZE path: {e}')
    if set(P) != set(S) or now != S: return verdict(False, f'G0: files differ from FREEZE: {sorted(k for k in S if now.get(k) != S[k])}')
    if '--expect-checker' in argv and now['checker'] != argv[argv.index('--expect-checker') + 1]:
        return verdict(False, 'checker sha differs from the expected frozen build')
    common = [P['common.' + k] for k in ('R', 'E', 'order', 'witness', 'cmap', 'span', 'list')] + [str(W)]
    lines = [json.loads(ln) for ln in (out / 'RESULTS.jsonl').read_text().splitlines()]
    units = {}
    for r in lines:
        if r.get('sha256') != S: return verdict(False, f"G0: line {r.get('unit')} carries other shas")
        if r['status'] == 'REJECTED': return verdict(False, f"G5: unit {r['unit']} REJECTED")
        units.setdefault(r['unit'], []).append(r)
    final = {}
    for u, rs in units.items():
        rs.sort(key=lambda r: r['attempt'])
        if [r['attempt'] for r in rs] not in ([1], [1, 2]): return verdict(False, f'G5: unit {u} attempts {len(rs)}')
        last = rs[-1]
        if last['attempt'] == 2 and not (last.get('cause_utc') and last['cause_utc'] < last['start_utc']
                                         and rs[0]['status'] == 'INFRA'):
            return verdict(False, f'G5: unit {u} rerun without an earlier cause / not after INFRA')
        final[u] = last
    plan = final.get('plan')
    if not plan or plan['status'] != 'VERIFIED' or plan['checker_json'].get('status') != 'PLAN_VERIFIED':
        return verdict(False, 'G1: no verified plan')
    if plan['argv_checker'] != [P['checker'], '--plan'] + common + ['--full', P['full.F'], P['full.transfer']]:
        return verdict(False, 'G1: plan argv is not the frozen one')
    nroots, ng, nl = plan['checker_json']['roots'], plan['checker_json']['group'], plan['checker_json']['list']
    l1, l2 = {}, []
    for u, r in final.items():
        if u == 'plan': continue
        if r['status'] != 'VERIFIED': return verdict(False, f'unit {u} not verified ({r["status"]})')
        a, v = r['argv_checker'], r['checker_json']
        if r['kind'] == 'L1':
            if a[:2] != [P['checker'], '--l1s'] or a[2:10] != common or len(a) != 14 or v.get('status') != 'L1_VERIFIED':
                return verdict(False, f'G2: unit {u} argv/verdict')
            if a[11] != P.get(f'prepass.{int(a[10])}'):
                return verdict(False, f'G3: unit {u} does not use root {a[10]}\'s frozen prepass file')
            if int(a[10]) != v['root_position'] or int(a[12]) != v['from'] or v['to'] != min(int(a[13]), v['cuts']):
                return verdict(False, f'G3: unit {u} argv/verdict range')
            l1.setdefault(v['root_position'], []).append((v['from'], v['to'], v['cuts']))
        elif r['kind'] == 'L2':
            if a[:2] != [P['checker'], '--l2s'] or a[2:10] != common or len(a) != 12 or v.get('status') != 'L2_VERIFIED':
                return verdict(False, f'G2: unit {u} argv/verdict')
            if int(a[10]) != v['from'] or v['to'] != min(int(a[11]), v['pairs']):
                return verdict(False, f'G4: unit {u} argv/verdict range')
            l2.append((v['from'], v['to'], v['pairs']))
        else:
            return verdict(False, f'unknown unit kind {r["kind"]}')
    cuts = {}
    for i in range(nroots):
        iv = sorted(l1.get(i, []))
        cs = {c for _, _, c in iv}
        if len(cs) != 1: return verdict(False, f'G3: root {i} cut counts {sorted(cs)}')
        C = cs.pop(); pos = 0
        for f, t, _ in iv:
            if f != pos or t < f: return verdict(False, f'G3: root {i} gap/overlap at {pos}')
            pos = t
        if pos != C: return verdict(False, f'G3: root {i} covers {pos} of {C} cuts')
        cuts[i] = C
    if set(l1) - set(range(nroots)): return verdict(False, 'G3: L1 lines for a root outside the plan')
    if sorted(k for k in P if k.startswith('prepass.')) != sorted(f'prepass.{i}' for i in range(nroots)):
        return verdict(False, 'G3: frozen prepass files do not match the plan roots')
    npairs = nl * ng; iv = sorted(l2); pos = 0
    if {p for _, _, p in iv} != {npairs}: return verdict(False, 'G4: pair count differs from |list| x |G|')
    for f, t, _ in iv:
        if f != pos or t < f: return verdict(False, f'G4: gap/overlap at pair {pos}')
        pos = t
    if pos != npairs: return verdict(False, f'G4: covers {pos} of {npairs} pairs')
    return verdict(True, f'circuit distance >= {W + 1}', sector=fz['sector'], W=W, cuts=cuts, pairs=npairs,
                   roots=nroots, group=ng, list=nl, sha256=S, units=len(final),
                   reruns=sorted(u for u, r in final.items() if r['attempt'] == 2))


def verdict(ok, why, **kw):
    print(json.dumps(dict({'status': 'TWOLEVEL_LOWER_BOUND_VERIFIED' if ok else 'NOT_VERIFIED', 'why': why}, **kw)))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
