import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
"""Matrix-root adapter, v1: acceptance of 'circuit-distance-matrix-root/1' certificates (the c488 / gen488 set).

Claim checked: for the pinned Stim circuit C (sha256), detector selection S in {all, X, Z} and observable mask K, no set of at most
cap fault events of C fires no detector of C and flips an observable in K. The reduction C -> (H, L) is EXACTLY the reviewed generic
adapter's (generic_algebra.derive: alphabet allowlist, undecomposed DEM signatures, projection onto S and K, merging, non-vacuity,
trivial symmetry group); this file adds no algebra. What differs from generic/1.1 is only the claim token, which (as gen488 produced it,
gen488/execution/certificates.py claim_for) binds the matrix and order by sha256 but not the circuit:
    claim = {format: 'circuit-distance-matrix-root/1', matrix_sha256, order_sha256, cap, symmetry_order: 1, roots: [0..nc-1]}
    claim_token = sha256(json.dumps(claim, sort_keys=True, separators=(',', ':')))
The circuit -> matrix binding is made here: the matrix is re-derived from the circuit bytes, so a certificate for any other matrix
fails the claim comparison. Every root chunk is then checked by the unchanged prod_check kernel.
Manifest: gen488's verified.json (producer output, untrusted): its 'claim' must equal the derived claim and its 'chunks' must list
every root once, in order, as root_<i>.trace.gz with sha256 and node count; traces are loose files next to it or in the tar named by
'proof_archive' (extracted to a temp dir, data filter).
usage: verify_matrix_root.py CERT_DIR --circuit FILE.stim --circuit-sha256 SHA --select X|Z|all --mask K --cap W [--threads N] --out R.json"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse, json, subprocess, tempfile, tarfile, time, hashlib
from production_algebra import need, sha, BASE, PROD_CHECK
from verify_production import file_sha
from generic_algebra import derive as generic_derive

FORMAT = 'circuit-distance-matrix-root/1'

def derive(spec, cap):
    """spec: {'source' (path), 'source_sha256', 'select', 'observable_mask'} -> (matrix, order, claim, evidence)."""
    g = dict(label='matrix-root', source=spec['source'], source_sha256=spec['source_sha256'], select=spec['select'],
             observable_mask=spec['observable_mask'], sources_sha256='0' * 64)   # generic claim/token discarded; only matrix/order kept
    matrix, order, _, evidence = generic_derive(g, cap)
    nc = int(matrix.split(b'\n', 1)[0].split()[2])
    trivial = (f'{nc} {nc}\n' + ' '.join(map(str, range(nc))) + '\n' + ' '.join(map(str, range(nc))) + '\n').encode()
    need(order == trivial, 'order is not the trivial-group order')
    claim = dict(format=FORMAT, matrix_sha256=sha(matrix), order_sha256=sha(order), cap=cap, symmetry_order=1, roots=list(range(nc)))
    claim['claim_token'] = sha(json.dumps(claim, sort_keys=True, separators=(',', ':')).encode())
    return matrix, order, claim, evidence

def chunk_list(m, claim):
    need(m.get('claim') == claim, 'manifest claim differs from the independently derived claim')
    chunks = m.get('chunks'); roots = claim['roots']
    need(isinstance(chunks, list) and len(chunks) == len(roots), 'missing/extra root chunks')
    for i, c in enumerate(chunks):
        need(c.get('root_position') == i and c.get('root') == roots[i] and c.get('file') == f'root_{i}.trace.gz', 'dropped/reordered root or wrong file')
        need(isinstance(c.get('sha256'), str) and len(c['sha256']) == 64 and isinstance(c.get('nodes'), int) and c['nodes'] > 0, 'bad chunk entry')
    return chunks

def verify(cert_dir, spec, cap, threads=2):
    need(1 <= threads <= 16, 'thread limit'); t0 = time.monotonic()
    matrix, order, claim, evidence = derive(spec, cap)
    cd = Path(cert_dir).resolve(); m = json.loads((cd / 'verified.json').read_text()); chunks = chunk_list(m, claim)
    with tempfile.TemporaryDirectory(prefix='matrix_root_') as tmp:
        tmp = Path(tmp); (tmp / 'matrix.hl').write_bytes(matrix); (tmp / 'order').write_bytes(order); src = cd
        if m.get('proof_archive'):
            need(m['proof_archive'] == 'proofs.tar.gz', 'proof archive name')
            with tarfile.open(cd / 'proofs.tar.gz') as tf: tf.extractall(tmp / 'p', filter='data')
            src = tmp / 'p'
        def one(c):
            proof = src / c['file']; need(file_sha(proof) == c['sha256'], 'proof hash mismatch')
            p = subprocess.run([str(PROD_CHECK), str(tmp / 'matrix.hl'), str(cap), str(tmp / 'order'), str(c['root_position']),
                                claim['claim_token'], str(proof)], capture_output=True, text=True, timeout=36000)
            need(p.returncode == 0, 'kernel rejection: ' + p.stderr); r = json.loads(p.stdout)
            need(r.get('status') == 'CHUNK_VERIFIED' and r.get('cap') == cap and r.get('root_position') == c['root_position']
                 and r.get('root') == c['root'] and r.get('nodes') == c['nodes'], 'kernel result mismatch')
            return r
        with ThreadPoolExecutor(max_workers=threads) as pool: checks = list(pool.map(one, chunks))
        size = sum((src / c['file']).stat().st_size for c in chunks)
    return {'status': 'FULL_LOWER_BOUND_VERIFIED', 'adapter': 'matrix-root/1', 'cap': cap, 'distance_at_least': cap + 1, 'claim': claim,
            'source_sha256': spec['source_sha256'], 'select': spec['select'], 'observable_mask': spec['observable_mask'], 'algebra': evidence,
            'root_checks': checks, 'nodes': sum(r['nodes'] for r in checks), 'compressed_bytes': size, 'seconds': time.monotonic() - t0,
            'checker_sha256': file_sha(PROD_CHECK), 'adapter_sha256': file_sha(Path(__file__).resolve()),
            'generic_algebra_sha256': file_sha(Path(__file__).resolve().parent / 'generic_algebra.py'),
            'scope': 'As generic/1.1 (pinned circuit, unit-cost fault events, projection onto the selected detectors and mask K, exact merging, '
                     'trivial group); the matrix-root/1 claim token binds matrix/order/cap, and this adapter binds the circuit by re-deriving the matrix.'}

if __name__ == '__main__':
    p = argparse.ArgumentParser(); p.add_argument('cert_dir'); p.add_argument('--circuit', required=True); p.add_argument('--circuit-sha256', required=True)
    p.add_argument('--select', required=True, choices=['all', 'X', 'Z']); p.add_argument('--mask', type=int, required=True); p.add_argument('--cap', type=int, required=True)
    p.add_argument('--threads', type=int, default=2); p.add_argument('--out', required=True); a = p.parse_args()
    spec = dict(source=a.circuit, source_sha256=a.circuit_sha256, select=a.select, observable_mask=a.mask)
    r = verify(a.cert_dir, spec, a.cap, a.threads); Path(a.out).write_text(json.dumps(r, indent=1) + '\n')
    print(json.dumps({k: v for k, v in r.items() if k not in ('root_checks', 'claim', 'algebra')}))
