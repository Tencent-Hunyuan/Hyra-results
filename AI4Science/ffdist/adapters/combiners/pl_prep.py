#!/usr/bin/env python3
"""UNTRUSTED prep for the two-level pilot checker (everything written here is re-checked by tlcheck).
usage: pl_prep.py R_MATRIX ECODE_BNB CMAP PERMS OUTDIR
Writes OUTDIR/E.matrix  (E' code in prod_check matrix format: m k n, then per column: mask deg d1..d_deg)
       OUTDIR/E.witness (|G| symmetry witnesses g, g^-1, pi, pi^-1, A, N in the ffdist direct format)
       OUTDIR/span.txt  (for each E' row i: 'len d1 .. d_len' = detector rows of R whose XOR is s_i on every R column)
       OUTDIR/cmap.txt  (copy: n, then per R column the E' column or -1)"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from witness_export import witness  # noqa: E402


def rd_prod(p):
    t = open(p).read().split(); m, k, n = int(t[0]), int(t[1]), int(t[2]); i = 3; cols = []
    for _ in range(n):
        mask, deg = int(t[i]), int(t[i + 1]); cols.append((sorted(int(x) for x in t[i + 2:i + 2 + deg]), mask)); i += 2 + deg
    return m, k, cols


def rd_bnb(p):
    f = open(p); nd, no, nc = map(int, f.readline().split()); cols = []
    for _ in range(nc):
        a = f.readline().split(); w = int(a[0]); cols.append((sorted(map(int, a[1:1 + w])), int(a[1 + w], 16)))
    return nd, no, cols


def main():
    rf, ef, cf, pf, out = sys.argv[1:6]; out = Path(out); out.mkdir(parents=True, exist_ok=True)
    m, k, R = rd_prod(rf); me, ke, E = rd_bnb(ef); assert ke == k
    (out / 'E.matrix').write_text(f'{me} {ke} {len(E)}\n' + ''.join(f"{o} {len(ds)} {' '.join(map(str, ds))}\n" for ds, o in E))
    t = open(pf).read().split(); ng, n = int(t[0]), int(t[1]); assert n == len(E)
    G = [list(map(int, t[2 + j * n:2 + (j + 1) * n])) for j in range(ng)]
    supp = [ds for ds, _ in E]; lab = [[j for j in range(k) if o >> j & 1] for _, o in E]
    lines = [str(ng)]
    for g in G:
        gi, p, pinv, A, N = witness(me, ke, n, supp, lab, g)
        lines += [' '.join(map(str, g)), ' '.join(map(str, gi)), ' '.join(map(str, p)), ' '.join(map(str, pinv))]
        lines += [' '.join(map(str, [len(r)] + r)) for r in A] + [' '.join(map(str, [len(r)] + r)) for r in N]
    (out / 'E.witness').write_text('\n'.join(lines) + '\n')
    ct = open(cf).read().split(); nc = int(ct[0]); assert nc == len(R) and int(ct[1]) == len(E)
    cmap = list(map(int, ct[2:2 + nc]))
    (out / 'cmap.txt').write_text(f'{nc}\n' + ' '.join(map(str, cmap)) + '\n')
    # span witness: rows of R as column bitmasks; target s_i over R columns; GF(2) elimination with combination tracking
    Hr = [0] * m
    for c, (ds, _) in enumerate(R):
        for d in ds: Hr[d] |= 1 << c
    piv = {}
    for idx, row in enumerate(Hr):
        comb = 1 << idx
        while row:
            b = row.bit_length() - 1
            if b not in piv: piv[b] = (row, comb); break
            pr, pc = piv[b]; row ^= pr; comb ^= pc
    rows = []
    for i in range(me):
        T = 0
        for c, kk in enumerate(cmap):
            if kk >= 0 and i in E[kk][0]: T |= 1 << c
        comb = 0
        while T:
            b = T.bit_length() - 1
            if b not in piv: raise SystemExit(f'SPAN fails for E row {i}')
            pr, pc = piv[b]; T ^= pr; comb ^= pc
        rows.append([d for d in range(m) if comb >> d & 1])
    (out / 'span.txt').write_text(f'{me}\n' + ''.join(' '.join(map(str, [len(r)] + r)) + '\n' for r in rows))
    print(f'E {me}x{len(E)} k={k}, |G|={ng}, R {m}x{len(R)}, span rows sizes {min(map(len, rows))}..{max(map(len, rows))}')


main()
