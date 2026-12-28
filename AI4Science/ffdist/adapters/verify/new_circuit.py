"""New-circuit workflow. UNTRUSTED producer side: nothing written here is believed until
`ffdist_frontdoor.py admit` re-verifies it with the reviewed adapters (generic/1.1 + prod_check + witness checks).

Layout of a user data root DIR (it mirrors the release bundle, so `ffdist_frontdoor.py --data DIR` reads it like the bundle):
    DIR/cert/schedules/FAMILY__label/SOURCES.json              pinned sector list (label, source, source_sha256, select, observable_mask)
    DIR/cert/schedules/FAMILY__label/circuits/LABEL.stim
    DIR/cert/schedules/FAMILY__label/chunks/LABEL_capC/        manifest.json + root_NNN.trace.gz   (prove)
    DIR/cert/schedules/FAMILY__label/results/LABEL_capC_verified.json                              (prove)
    DIR/cert/schedules/FAMILY__label/witness/LABEL_wW.json     full-DEM signatures of a weight-W logical fault set (search)
    DIR/dataset/records/candidates/LABEL.json           candidate record (record); `ffdist_frontdoor.py admit` appends it to records/SET.jsonl

    python3 producer/new_circuit.py ingest  CIRCUIT.stim --root DIR --family F --label L --select all|X|Z --mask K
    python3 producer/new_circuit.py search  --root DIR --family F --label L --max-weight W [--timeout S]
    python3 producer/new_circuit.py prove   --root DIR --family F --label L --cap C [--threads N]
    python3 producer/new_circuit.py record  --root DIR --family F --label L --cap C --witness FILE --set SET --code-name NAME
                                            --n N --k K --rounds T --experiment E --noise-model M --p P --readout R

search is a SEARCH (bnb, exhaustive at each weight but without a proof object): its "no logical below W" is not evidence.
The certified statement comes from prove (a complete trace certificate) plus the witness, both re-checked by ffdist_frontdoor.py admit.
"""
import argparse, hashlib, json, os, shutil, subprocess, sys, tempfile, time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

PKG = Path(__file__).resolve().parents[1]
REPO_ROOT = PKG.parent
sys.path.insert(0, str(PKG / 'demgen'))          # Stim-free DEM builder (the reviewed demgen shim)
sys.path.insert(1, str(PKG / 'scripts'))
from production_algebra import need, sha                   # noqa: E402
import generic_algebra                                      # noqa: E402
import verify_generic                                       # noqa: E402
from verify_production import file_sha                     # noqa: E402


def fam_dir(a):
    """One directory, and one SOURCES.json, PER SECTOR: cert/schedules/FAMILY__label/. The reviewed generic/1.1 claim binds the sha256
    of the whole SOURCES.json, so adding a second sector to a shared SOURCES.json would invalidate the first sector's certificate
   ; a per-sector SOURCES.json never changes after its sector is ingested."""
    need(a.family.replace('_', '').isalnum() and a.family.islower() and '__' not in a.family, 'family must be lower-case alphanumeric/_ (no "__")')
    need(a.label.replace('_', '').isalnum(), 'label must be alphanumeric/_')
    return Path(a.root) / 'cert' / 'schedules' / f'{a.family}__{a.label.lower()}'


def spec_of(a):
    f = fam_dir(a) / 'SOURCES.json'
    return verify_generic.load_spec(f, a.label, hashlib.sha256(f.read_bytes()).hexdigest())


def pinned_by_artefacts(d):
    """Anything in the sector directory that binds its SOURCES.json / circuit: certificates, results, witnesses, candidate records."""
    return [str(p.relative_to(d)) for sub in ('chunks', 'results', 'witness') for p in sorted((d / sub).glob('*'))] if d.exists() else []


def cmd_ingest(a):
    d = fam_dir(a); src = d / 'SOURCES.json'; dst = d / 'circuits' / f'{a.label}.stim'
    if src.exists() or dst.exists():          # checked BEFORE anything is written: never overwrite a pinned circuit
        pins = pinned_by_artefacts(d)
        if not a.force:
            print(json.dumps({'status': 'REFUSED', 'reason': f'sector {a.family}/{a.label} already ingested ({d}); use a new label, or --force if nothing pins it',
                              'pinned_by': pins[:10]})); sys.exit(2)
        if pins:
            print(json.dumps({'status': 'REFUSED', 'reason': '--force refused: certificates/results/witnesses pin this sector', 'pinned_by': pins[:10]})); sys.exit(2)
    data = Path(a.circuit).read_bytes()
    S = {'family': a.family, 'sectors': [{'label': a.label, 'source': f'circuits/{a.label}.stim', 'source_sha256': sha(data), 'select': a.select,
                                           'observable_mask': a.mask}]}
    stage = d.parent / f'.{d.name}.ingest'          # validate in a staging directory; publish only if the reviewed adapter accepts
    if stage.exists():
        shutil.rmtree(stage)
    (stage / 'circuits').mkdir(parents=True); (stage / 'circuits' / f'{a.label}.stim').write_bytes(data)
    (stage / 'SOURCES.json').write_text(json.dumps(S, indent=1) + '\n')
    try:   # the reviewed adapter must accept the circuit before anything is pinned (alphabet, determinism, selection, mask, limits)
        f = stage / 'SOURCES.json'; spec = verify_generic.load_spec(f, a.label, hashlib.sha256(f.read_bytes()).hexdigest())
        _, _, claim, ev = generic_algebra.derive(spec, 1)
    except (ValueError, SystemExit) as e:
        shutil.rmtree(stage); print(json.dumps({'status': 'REFUSED', 'reason': str(e)})); sys.exit(2)
    if d.exists():
        shutil.rmtree(d)                            # only reached with --force and no pinning artefacts
    os.replace(stage, d)
    print(json.dumps({'status': 'INGESTED', 'sector_dir': str(d), 'source_sha256': sha(data), 'sources_sha256': hashlib.sha256(src.read_bytes()).hexdigest(), **ev}))


def cmd_search(a):
    d = fam_dir(a); (d / 'witness').mkdir(exist_ok=True); log = []
    for W in range(1, a.max_weight + 1):
        out = d / 'witness' / f'{a.label}_w{W}.json'; t = time.monotonic()
        p = subprocess.run([sys.executable, '-I', '-c', 'import sys, runpy; sys.argv = %r; runpy.run_path(%r, run_name="__main__")'
                            % ([str(PKG / 'verify' / 'find_witness.py'), str((d / 'SOURCES.json').resolve()), a.label, str(W), str(out.resolve()), str(a.timeout)],
                               str(PKG / 'verify' / 'find_witness.py'))], cwd=tempfile.gettempdir(),   # isolated: -I and a neutral cwd
                           capture_output=True, text=True)
        w = json.loads(out.read_text()) if out.exists() else {}
        found = bool(w.get('witness'))
        log.append({'W': W, 'found': found, 'seconds': round(time.monotonic() - t, 2), 'search_log': w.get('search_log', p.stderr[-200:])})
        if found:
            print(json.dumps({'status': 'FOUND', 'weight': len(w['witness']), 'witness_file': str(out), 'method': w.get('method'), 'search': log}))
            return
        out.unlink(missing_ok=True)
    print(json.dumps({'status': 'NOT_FOUND', 'max_weight': a.max_weight, 'search': log})); sys.exit(1)


def cmd_prove(a):
    """As cert/generic/scripts/run_generic.py: produce every root chunk with the packaged prod_gen, then run the reviewed acceptance."""
    d = fam_dir(a); spec = spec_of(a); mat, order, claim, ev = generic_algebra.derive(spec, a.cap)
    cd = d / 'chunks' / f'{a.label}_cap{a.cap}'; cd.mkdir(parents=True, exist_ok=True)
    (cd / 'matrix.hl').write_bytes(mat); (cd / 'order').write_bytes(order)
    prod = Path(os.environ.get('FFDIST_PROD_GEN', str(REPO_ROOT / 'producers' / 'bin' / 'direct_stream_gen'))); t0 = time.monotonic()

    def one(pos):
        out = cd / f'root_{pos:03d}.trace.gz'; part = cd / f'root_{pos:03d}.partial'
        r = subprocess.run([str(prod), str(cd / 'matrix.hl'), str(a.cap), str(cd / 'order'), str(pos), claim['claim_token'], str(part)],
                           capture_output=True, text=True)
        if r.returncode:
            raise SystemExit(f'producer stopped at root {pos} (a logical of weight <= {a.cap} exists, or an error): {(r.stdout + r.stderr)[-300:]}')
        j = json.loads(r.stdout); need(j['status'] == 'PRODUCED_CHUNK' and j['root_position'] == pos, 'producer identity'); os.replace(part, out)
        return {'root_position': pos, 'root': j['root'], 'file': out.name, 'sha256': file_sha(out), 'nodes': j['nodes']}
    with ThreadPoolExecutor(max_workers=a.threads) as pool:
        chunks = list(pool.map(one, range(len(claim['roots']))))
    (cd / 'manifest.json').write_text(json.dumps({'claim': claim, 'chunks': chunks}, indent=1) + '\n')
    prod_s = time.monotonic() - t0
    res = verify_generic.verify(cd / 'manifest.json', spec, a.cap, a.threads)
    (d / 'results').mkdir(exist_ok=True); rp = d / 'results' / f'{a.label}_cap{a.cap}_verified.json'
    rp.write_text(json.dumps(res, indent=1) + '\n')
    print(json.dumps({'status': res['status'], 'distance_at_least': res['distance_at_least'], 'roots': len(chunks), 'nodes': res['nodes'],
                      'bytes': res['compressed_bytes'], 'produce_seconds': round(prod_s, 1), 'check_seconds': round(res['seconds'], 1), 'result': str(rp)}))


def cmd_record(a):
    """Write a candidate cd-dataset/1 record from the artefacts. Only ffdist_frontdoor.py admit decides whether it is admitted."""
    d = fam_dir(a); root = Path(a.root); spec = spec_of(a); rel = lambda p: str(Path(p).resolve().relative_to(root.resolve()))
    res_p = d / 'results' / f'{a.label}_cap{a.cap}_verified.json'; res = json.loads(res_p.read_text())
    w = json.loads(Path(a.witness).read_text()); sig = w['witness']; W = len(sig); lo = res['distance_at_least']
    rec = {'schema': 'cd-dataset/1', 'id': f'{a.set}/{a.code_name}/{a.label}/{a.basis}', 'set': a.set,
           'code': {'name': a.code_name, 'family': a.family, 'n': a.n, 'k': a.k},
           'circuit': {'file': rel(spec['source']), 'sha256': spec['source_sha256'],
                       'T': a.rounds, 'experiment': a.experiment, 'provenance': 'own'},
           'noise': {'model': a.noise_model, 'p': a.p, 'readout': a.readout},
           'sector': {'basis': a.basis, 'select': {'all': 'all detectors', 'X': 'record-basis X detectors', 'Z': 'record-basis Z detectors'}[spec['select']],
                      'observables': a.observables or f"observable mask {spec['observable_mask']}", 'observable_mask': spec['observable_mask']},
           'distance': {'lower': lo, 'upper': W, 'exact': lo == W},
           'evidence': {'lower_level': 'L-cert', 'upper_level': 'replayed', 'lower_ref': rel(res_p), 'upper_ref': rel(a.witness)},
           'witness': {'weight': W, 'signatures': sig, 'file': rel(a.witness), 'sha256': file_sha(a.witness)},
           'certificate': {'adapter': 'generic/1.1', 'cap': a.cap, 'claim_token': res['claim']['claim_token'], 'nodes': res['nodes'],
                           'compressed_bytes': res['compressed_bytes'], 'storage': 'shipped', 'sha256': file_sha(res_p),
                           'verified_json': rel(res_p), 'chunk_dir': rel(d / 'chunks' / f'{a.label}_cap{a.cap}'),
                           'sources_sha256': spec['sources_sha256'], 'distance_at_least': lo}}
    out = root / 'dataset' / 'records' / 'candidates' / f'{a.label}.json'; out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(rec, indent=1) + '\n'); print(json.dumps({'status': 'CANDIDATE_WRITTEN', 'file': str(out), 'id': rec['id'], 'distance': rec['distance']}))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    for name in ('ingest', 'search', 'prove', 'record'):
        q = sub.add_parser(name)
        if name == 'ingest':
            q.add_argument('circuit')
        q.add_argument('--root', required=True); q.add_argument('--family', required=True); q.add_argument('--label', required=True)
        if name == 'ingest':
            q.add_argument('--select', required=True, choices=['all', 'X', 'Z']); q.add_argument('--mask', type=int, required=True)
            q.add_argument('--force', action='store_true', help='replace an ingested sector that nothing pins yet')
        if name == 'search':
            q.add_argument('--max-weight', type=int, required=True); q.add_argument('--timeout', type=int, default=600)
        if name in ('prove', 'record'):
            q.add_argument('--cap', type=int, required=True)
        if name == 'prove':
            q.add_argument('--threads', type=int, default=1)
        if name == 'record':
            for f, t in (('--witness', str), ('--set', str), ('--code-name', str), ('--n', int), ('--k', int), ('--rounds', int), ('--experiment', str),
                         ('--noise-model', str), ('--p', float), ('--readout', str), ('--basis', str)):
                q.add_argument(f, type=t, required=True)
            q.add_argument('--observables')
    a = p.parse_args()
    {'ingest': cmd_ingest, 'search': cmd_search, 'prove': cmd_prove, 'record': cmd_record}[a.cmd](a)


if __name__ == '__main__':
    main()
