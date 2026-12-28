import sys, os
_ADAPTERS_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(_ADAPTERS_ROOT, "demgen"))
sys.path.insert(1, os.path.join(_ADAPTERS_ROOT, "scripts"))
"""UNTRUSTED witness finder (its output is checked by generic_upper.py). Runs the probe bnb (1 thread) at weight W on
the projected matrix of a sector; lifts each projected column to a pure full signature (all detectors inside the selection) when
one exists; if the lift fails, falls back to bnb on the full DEM restricted to mask K. Writes WITNESS.json (full signatures).
usage: find_witness.py SOURCES.json LABEL W OUT.json [timeout_s]"""
import json, subprocess, tempfile, stim
from pathlib import Path
from generic_algebra import derive
from verify_generic import load_spec
from dem_algebra import columns
BNB = os.environ.get('FFDIST_BNB', os.path.join(os.path.dirname(_ADAPTERS_ROOT), 'producers', 'bin', 'direct_bnb'))

def bnb(cols, nd, no, W, timeout):
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as f:
        f.write(f'{nd} {no} {len(cols)}\n' + ''.join(f"{len(ds)} {' '.join(map(str, ds))} {o:x} {j}\n" for j, (ds, o) in enumerate(cols)))
        f.write(f"{len(cols)} {' '.join(map(str, range(len(cols))))}\n"); name = f.name
    try: out = subprocess.run([BNB, name, str(W), '1'], capture_output=True, text=True, timeout=timeout).stdout
    except subprocess.TimeoutExpired: out = 'TIMEOUT'
    os.unlink(name)
    if 'FOUND' not in out: return None, out.split('\n')[0]
    line = out.split('\n')[0]
    return ([int(line.split()[-1])] if ' col ' in line else list(map(int, line.split('cols')[1].split()))), line

spec = load_spec(sys.argv[1], sys.argv[2]); W = int(sys.argv[3]); timeout = int(sys.argv[5]) if len(sys.argv) > 5 else 600
mat, order, claim, ev = derive(spec, max(1, W - 1)); K = int(spec['observable_mask'])
c = stim.Circuit.from_file(spec['source']); full = columns(c)
lines = mat.decode().split('\n'); nd, nk, nc = map(int, lines[0].split())
pcols = [(tuple(map(int, l.split()[2:])), int(l.split()[0])) for l in lines[1:1 + nc]]
# reconstruct the selection exactly as generic_algebra does (selected detector ids, in order)
from generic_algebra import scan
kinds, _ = scan(c); sel = list(range(c.num_detectors)) if spec['select'] == 'all' else [i for i, k in enumerate(kinds) if k == spec['select']]
remap = {o: n for n, o in enumerate(sel)}; kbits = [b for b in range(c.num_observables) if K >> b & 1]
def image(ds, o): return (tuple(remap[d] for d in ds if d in remap), sum(1 << r for r, b in enumerate(kbits) if o >> b & 1))
pure = {}
for ds, o in full:
    if all(d in remap for d in ds): pure.setdefault(image(ds, o), (ds, o))
sol, line = bnb(pcols, nd, max(1, nk), W, timeout); method = None; wit = None
if sol is not None:
    imgs = [pcols[j] for j in sol]
    if all(i in pure for i in imgs): wit = [pure[i] for i in imgs]; method = 'projected+pure-lift'
if wit is None:
    back = {}
    for ds, o in full:
        if ds or o & K: back.setdefault((ds, o & K), (ds, o))
    fcols = sorted(back)
    sol2, line2 = bnb(fcols, c.num_detectors, c.num_observables, W, timeout)
    if sol2 is not None: wit = [back[fcols[j]] for j in sol2]; method = 'full-DEM'
    line = line + ' | full: ' + line2
need_ok = wit is not None
json.dump({'label': spec['label'], 'W': W, 'method': method, 'search_log': line,
           'witness': [{'detectors': list(ds), 'observables': [b for b in range(64) if o >> b & 1]} for ds, o in (wit or [])]},
          open(sys.argv[4], 'w'), indent=1)
print(spec['label'], 'W', W, 'method', method, 'weight', len(wit) if wit else None, '|', line)
