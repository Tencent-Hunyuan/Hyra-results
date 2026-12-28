#!/usr/bin/env python3
"""UNTRUSTED two-gross exporter (everything written here is re-checked in Lean: planOK / transferOK).
usage: twogross_export.py SECTOR STIM STIM_SHA256 SYMDEM SYMDEM_SHA256 OUTDIR      (SECTOR: Z | X)
Writes OUTDIR/R.matrix  the reduced DEM sym_bb288_SECTOR_T18 (prod matrix format: m k n, then per column: mask deg d..)
       OUTDIR/F.matrix  the full DEM of the pinned circuit (all detectors, all 12 observables; Stim, undecomposed)
       OUTDIR/transfer  kappa (full column -> reduced column, R.n = dropped), P (reduced detector r = full detector
                        sel[r], sel = the detectors whose records are all SECTOR-basis), A = 1, N = 0
       OUTDIR/export.json  shas, counts, and every full column that has no reduced image (if any)
Exit 0 only if every full column with a nonzero projection has an equal reduced column."""
import hashlib, json, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import stim  # noqa: E402
from generic_algebra import scan  # noqa: E402
from dem_algebra import columns  # noqa: E402


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rd_sym(p):
    f = open(p); nd, no, nc = map(int, f.readline().split()); cols = []
    for _ in range(nc):
        a = f.readline().split(); w = int(a[0]); cols.append((tuple(sorted(map(int, a[1:1 + w]))), int(a[1 + w], 16)))
    return nd, no, cols  # the file continues with its symmetry section (not used here)


def main():
    sector, stim_p, stim_sha, sym_p, sym_sha, out = sys.argv[1:7]
    out = Path(out); out.mkdir(parents=True, exist_ok=True)
    assert sector in ('Z', 'X')
    assert sha(stim_p) == stim_sha, 'circuit sha'
    assert sha(sym_p) == sym_sha, 'sym DEM sha'
    rm, rk, R = rd_sym(sym_p)
    assert len(set(R)) == len(R), 'duplicate reduced columns'
    (out / 'R.matrix').write_text(f'{rm} {rk} {len(R)}\n' + ''.join(f"{o} {len(ds)} {' '.join(map(str, ds))}\n" for ds, o in R))
    circuit = stim.Circuit.from_file(stim_p)
    kinds, census = scan(circuit)
    sel = [i for i, k in enumerate(kinds) if k == sector]
    remap = {d: r for r, d in enumerate(sel)}
    fk = circuit.num_observables
    assert (len(sel), fk) == (rm, rk), f'selection {len(sel)} detectors / {fk} observables vs R {rm} / {rk}'
    full = columns(circuit)
    index = {c: i for i, c in enumerate(R)}
    kappa, miss = [], []
    for ds, logical in full:
        proj = (tuple(sorted(remap[d] for d in ds if d in remap)), logical)
        if not proj[0] and not logical:
            kappa.append(len(R))
        elif proj in index:
            kappa.append(index[proj])
        else:
            kappa.append(None); miss.append([list(ds), logical, list(proj[0])])
    used = sorted(set(k for k in kappa if k is not None and k < len(R)))
    rep = {'sector': sector, 'stim': stim_p, 'stim_sha256': stim_sha, 'symdem': sym_p, 'symdem_sha256': sym_sha,
           'full_detectors': circuit.num_detectors, 'full_observables': fk, 'full_columns': len(full),
           'selected_detectors': len(sel), 'reduced_columns': len(R), 'dropped': kappa.count(len(R)),
           'reduced_columns_hit': len(used), 'missing': len(miss), 'missing_first': miss[:20], 'census': census,
           'exporter_sha256': sha(__file__), 'stim_version': stim.__version__}
    if not miss:
        (out / 'F.matrix').write_text(f'{circuit.num_detectors} {fk} {len(full)}\n' +
                                      ''.join(f"{lg} {len(ds)} {' '.join(map(str, ds))}\n" for ds, lg in full))
        w = [' '.join(map(str, kappa))] + [f'1 {sel[r]}' for r in range(rm)] + [f'1 {j}' for j in range(fk)] + ['0'] * fk
        (out / 'transfer').write_text('\n'.join(w) + '\n')
        rep.update({f: sha(out / f) for f in ('R.matrix', 'F.matrix', 'transfer')})
    (out / 'export.json').write_text(json.dumps(rep, indent=1) + '\n')
    print(json.dumps({k: rep[k] for k in ('sector', 'full_columns', 'dropped', 'reduced_columns', 'reduced_columns_hit', 'missing')}))
    return 0 if not miss else 3


if __name__ == '__main__':
    sys.exit(main())
