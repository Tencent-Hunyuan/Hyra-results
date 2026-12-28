"""Single entry point for certificate acceptance.

    python3 verify.py [--backend demgen|stim] [--ref-kernel] [--threads N] --out RESULT.json \
        ADAPTER CASE CAP MANIFEST

ADAPTER CASE examples: production errorX | gross Z | ibm 108X | colour 7,Z,2,3,6,5,4,1,3,4,7,6,5,2 |
    generic surgery:surg_d5_m5_X_all | generic nc2026:nc_bb36_cnot
The adapter's own verify() (unchanged reviewed code) re-derives the claim from
the pinned circuit, binds the manifest and runs prod_check on every root chunk;
only its FULL_LOWER_BOUND_VERIFIED status certifies the bound. --backend demgen
(default) supplies the `stim` module from demgen, so Stim is not used at all.
--ref-kernel additionally re-checks every chunk with the independent Python
kernel ref_check.py (slow; N-version check).
"""
import argparse
import json
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = ROOT.parent
GADGET_SOURCES = {'surgery': '1bee1cb3a3af0a7c28d1a60738de329fe244de2c824d08ec4c66c8622b0a67b6',
                  'nc2026': 'f79a94b5c29e48f685a95bbd9e3a8bce6857a218eed8a976f39f03f5d1edab31'}


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('adapter', choices=['production', 'gross', 'ibm', 'color', 'colour', 'generic'])
    p.add_argument('case')
    p.add_argument('cap', type=int)
    p.add_argument('manifest')
    p.add_argument('--backend', choices=['demgen', 'stim'], default='demgen')
    p.add_argument('--threads', type=int, default=2)
    p.add_argument('--ref-kernel', action='store_true')
    p.add_argument('--out', required=True)
    a = p.parse_args()
    if a.backend == 'demgen':
        sys.path.insert(0, str(ROOT / 'demgen'))
    sys.path.insert(1, str(ROOT / 'scripts'))
    import stim
    if (a.backend == 'demgen') != stim.__version__.startswith('demgen-'):
        raise SystemExit(f'backend mismatch: imported stim from {stim.__file__}')
    case = a.case
    if a.adapter == 'production':
        from verify_production import verify
        from production_algebra import derive
        threads = min(a.threads, 4)
    elif a.adapter == 'gross':
        from verify_gross import verify
        from gross_algebra import derive
        threads = a.threads
    elif a.adapter == 'ibm':
        from verify_ibm import verify
        from ibm_algebra import derive
        threads = a.threads
    elif a.adapter in ('color', 'colour'):
        from verify_color import verify
        from color_algebra import derive
        d, basis, *schedule = a.case.split(',')
        case = (int(d), basis, tuple(int(t) for t in schedule))
        threads = a.threads
    else:
        # generic adapter: CASE = family:label, with the family's SOURCES.json pinned here
        import verify_generic
        from generic_algebra import derive
        family, label = a.case.split(':')
        sources = ROOT / 'production' / 'gadgets' / 'cert' / 'schedules' / family / 'SOURCES.json'
        case = verify_generic.load_spec(sources, label, GADGET_SOURCES[family])
        verify = verify_generic.verify
        threads = a.threads
    started = time.monotonic()
    result = verify(a.manifest, case, a.cap, threads)
    if result.get('status') != 'FULL_LOWER_BOUND_VERIFIED':
        raise SystemExit('not verified')
    result['dem_backend'] = {'backend': a.backend, 'stim_version': stim.__version__, 'module': stim.__file__}
    if a.ref_kernel:
        matrix, order, claim, _ = derive(case, a.cap)
        mp = Path(a.manifest).resolve()
        chunks = json.loads(mp.read_text())['chunks']
        with tempfile.TemporaryDirectory(prefix='ref_kernel_') as tmp:
            (Path(tmp) / 'matrix').write_bytes(matrix)
            (Path(tmp) / 'order').write_bytes(order)

            def one(c):
                r = subprocess.run([sys.executable, str(ROOT / 'scripts' / 'ref_check.py'), str(Path(tmp) / 'matrix'),
                                    str(a.cap), str(Path(tmp) / 'order'), str(c['root_position']), claim['claim_token'],
                                    str(mp.parent / c['file'])], capture_output=True, text=True)
                if r.returncode:
                    raise SystemExit('ref_check rejected root %d: %s' % (c['root_position'], r.stderr))
                out = json.loads(r.stdout)
                if out['nodes'] != c['nodes']:
                    raise SystemExit('ref_check node count differs at root %d' % c['root_position'])
                return out['nodes']
            with ThreadPoolExecutor(max_workers=a.threads) as pool:
                nodes = sum(pool.map(one, chunks))
        result['ref_kernel'] = {'status': 'ALL_CHUNKS_VERIFIED', 'chunks': len(chunks), 'nodes': nodes}
    result['wall_seconds'] = time.monotonic() - started
    Path(a.out).write_text(json.dumps(result, indent=2) + '\n')
    keep = ('status', 'cap', 'distance_at_least', 'nodes', 'compressed_bytes', 'seconds', 'dem_backend', 'ref_kernel')
    print(json.dumps({k: result[k] for k in keep if k in result}))


if __name__ == '__main__':
    main()
