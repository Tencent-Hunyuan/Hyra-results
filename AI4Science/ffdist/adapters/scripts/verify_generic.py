import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
"""Full acceptance for a generic-adapter sector: re-derive matrix/order/claim from the pinned circuit (generic_algebra), validate
the manifest (verify_production.validate_manifest, unchanged), and re-check every root chunk with the unchanged prod_check kernel.
usage: verify_generic.py MANIFEST --sources SOURCES.json --sources-sha256 SHA --label LABEL --cap W --threads N --out RESULT.json"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse, json, subprocess, tempfile, time, os, hashlib
from production_algebra import need, BASE, PROD_CHECK
from verify_production import file_sha, validate_manifest
from generic_algebra import derive

def load_spec(sources, label, sources_sha256=None):
    raw = Path(sources).read_bytes(); h = hashlib.sha256(raw).hexdigest()
    need(sources_sha256 is None or sources_sha256 == h, 'SOURCES.json hash differs from the pinned --sources-sha256')
    S = json.loads(raw); m = [s for s in S['sectors'] if s['label'] == label]; need(len(m) == 1, 'label not unique')
    return dict(m[0], source=str(Path(sources).resolve().parent / m[0]['source']), sources_sha256=h)

def verify(manifest_path, spec, cap, threads=8):
    need(1 <= threads <= 16, 'thread limit'); t0 = time.monotonic()
    matrix, order, claim, evidence = derive(spec, cap)
    mp = Path(manifest_path).resolve(); chunks = validate_manifest(json.loads(mp.read_text()), claim)
    with tempfile.TemporaryDirectory(prefix='generic_checked_inputs_') as tmp:
        mat = Path(tmp) / 'matrix.hl'; of = Path(tmp) / 'order'; mat.write_bytes(matrix); of.write_bytes(order)
        def one(c):
            proof = mp.parent / c['file']; need(file_sha(proof) == c['sha256'], 'proof hash mismatch')
            p = subprocess.run([str(PROD_CHECK), str(mat), str(cap), str(of), str(c['root_position']), claim['claim_token'], str(proof)],
                               capture_output=True, text=True, timeout=36000)
            need(p.returncode == 0, 'kernel rejection: ' + p.stderr); r = json.loads(p.stdout)
            need(r.get('status') == 'CHUNK_VERIFIED' and r.get('cap') == cap and r.get('root_position') == c['root_position'] and r.get('root') == c['root'] and r.get('nodes') == c['nodes'], 'kernel result mismatch')
            return r
        with ThreadPoolExecutor(max_workers=threads) as pool: checks = list(pool.map(one, chunks))
    return {'status': 'FULL_LOWER_BOUND_VERIFIED', 'sector': spec['label'], 'cap': cap, 'distance_at_least': cap + 1,
            'claim': claim, 'sources_sha256': spec['sources_sha256'], 'algebra': evidence, 'root_checks': checks, 'nodes': sum(r['nodes'] for r in checks),
            'compressed_bytes': sum((mp.parent / c['file']).stat().st_size for c in chunks), 'seconds': time.monotonic() - t0,
            'checker_sha256': file_sha(PROD_CHECK), 'adapter_sha256': file_sha(Path(__file__).resolve().parent / 'generic_algebra.py'),
            'scope': ('Pinned Stim circuit (source_sha256): no set of <= cap fault events (elementary outcomes of the circuit\'s own noise '
                      'channels, unit cost each) fires no detector and flips an observable in observable_mask. Exact undecomposed DEM '
                      'extraction (Stim trusted), projection onto the selected detectors (a sound relaxation), exact merging, trivial '
                      'symmetry group (every merged column is a root).')}

if __name__ == '__main__':
    p = argparse.ArgumentParser(); p.add_argument('manifest'); p.add_argument('--sources', required=True); p.add_argument('--label', required=True); p.add_argument('--sources-sha256', required=True)
    p.add_argument('--cap', type=int, required=True); p.add_argument('--threads', type=int, default=8); p.add_argument('--out', required=True); a = p.parse_args()
    r = verify(a.manifest, load_spec(a.sources, a.label, a.sources_sha256), a.cap, a.threads); tmp = a.out + '.tmp'; Path(tmp).write_text(json.dumps(r, indent=1) + '\n'); os.replace(tmp, a.out)
    print(json.dumps({k: v for k, v in r.items() if k not in ('root_checks', 'claim', 'algebra')}))
