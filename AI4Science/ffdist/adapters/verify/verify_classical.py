"""Entry point for classical-code certificates (classical path: cl_check kernel + cl_companion).

    python3 verify_classical.py SPEC CAP MANIFEST [--witness WITNESS.json] [--ref-kernel] [--threads N]
                                [--cores LIST] --out RESULT.json

The companion (classical/scripts/cl_companion.py) builds H from the spec itself (TS 38.212 tables, IEEE base
matrices, or the Tanner generator), checks (n, k), verifies the block-cyclic automorphism, derives the orbit roots
and the claim, binds the manifest and checks every chunk with the pinned cl_check kernel (sha e6566f07). Its
FULL_LOWER_BOUND_VERIFIED means: no nonzero codeword of weight <= CAP. --witness also checks an explicit codeword
(distance <= weight). --ref-kernel re-checks every chunk with the independent Python kernel (ref_check.py --classical).
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import cl_companion as cl  # noqa: E402


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('spec')
    p.add_argument('cap', type=int)
    p.add_argument('manifest')
    p.add_argument('--witness')
    p.add_argument('--ref-kernel', action='store_true')
    p.add_argument('--threads', type=int, default=2)
    p.add_argument('--cores', default=None, help='CPU list for the kernel processes (taskset); default: this process\'s own CPU affinity')
    p.add_argument('--out', required=True)
    a = p.parse_args()
    spec = json.loads(Path(a.spec).read_text())
    cores = [int(c) for c in a.cores.split(',')] if a.cores else sorted(os.sched_getaffinity(0))
    t0 = time.monotonic()
    result = cl.verify(spec, a.manifest, a.cap, a.threads, cores)
    if result.get('status') != 'FULL_LOWER_BOUND_VERIFIED':
        raise SystemExit('not verified')
    if a.ref_kernel:
        mat, order, claim, _ = cl.claim(spec, a.cap)
        mp = Path(a.manifest).resolve()
        chunks = json.loads(mp.read_text())['chunks']
        with tempfile.TemporaryDirectory(prefix='ref_classical_') as tmp:
            (Path(tmp) / 'matrix').write_bytes(mat)
            (Path(tmp) / 'order').write_bytes(order)

            def one(c):
                r = subprocess.run([sys.executable, str(ROOT / 'scripts' / 'ref_check.py'), str(Path(tmp) / 'matrix'),
                                    str(a.cap), str(Path(tmp) / 'order'), str(c['root_position']), claim['claim_token'],
                                    str(mp.parent / c['file']), '--classical'], capture_output=True, text=True)
                if r.returncode or json.loads(r.stdout)['nodes'] != c['nodes']:
                    raise SystemExit('ref_check rejected root %d: %s' % (c['root_position'], r.stderr))
                return c['nodes']
            with ThreadPoolExecutor(max_workers=a.threads) as pool:
                nodes = sum(pool.map(one, chunks))
        result['ref_kernel'] = {'status': 'ALL_CHUNKS_VERIFIED', 'chunks': len(chunks), 'nodes': nodes}
    if a.witness:
        w = cl.witness(spec, a.witness)
        result['witness'] = w
        result['exact_distance'] = w['distance_at_most'] if w['distance_at_most'] == a.cap + 1 else None
    result['wall_seconds'] = time.monotonic() - t0
    Path(a.out).write_text(json.dumps(result, indent=1) + '\n')
    keep = ('status', 'distance_at_least', 'exact_distance', 'nodes', 'checker_sha256', 'companion_sha256', 'ref_kernel', 'wall_seconds')
    print(json.dumps({k: result[k] for k in keep if k in result}))


if __name__ == '__main__':
    main()
