"""Classical-code certificate companion.

Builds H from a JSON code specification (TS 38.212 5G-NR tables, QC-LDPC base
matrices, punctured 5G-NR, or the Tanner (155,64,20) generator), checks (n, k),
verifies the block-cyclic automorphism, derives the orbit roots and claim token,
and either verifies a manifest of root chunks (FULL_LOWER_BOUND_VERIFIED,
distance >= cap+1) or checks an explicit codeword (UPPER_WITNESS_VERIFIED,
distance <= weight).

Code specs (JSON):
  {"family":"5gnr","bg":"BG1"|"BG2","Z":Z,"layers":j|"all","tables":PATH,"tables_sha256":HEX}
  {"family":"qcbase","code":NAME,"codes":PATH,"codes_sha256":HEX}
  {"family":"punct5gnr","bg":"BG1"|"BG2","Z":Z,"layers":j,"punctured_blocks":[0,1],"tables":PATH,"tables_sha256":HEX}
  {"family":"tanner155"}

usage: cl_companion.py spec.json --verify MANIFEST --cap W --threads T --core CORES --out RESULT
       cl_companion.py spec.json --witness WITNESS.json --out RESULT
       cl_companion.py spec.json --emit DIR --cap W
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent


def locate(p):
    q = Path(p)
    return q if q.exists() else HERE.parent / 'data' / q.name


LS = [
    [2, 4, 8, 16, 32, 64, 128, 256],
    [3, 6, 12, 24, 48, 96, 192, 384],
    [5, 10, 20, 40, 80, 160, 320],
    [7, 14, 28, 56, 112, 224],
    [9, 18, 36, 72, 144, 288],
    [11, 22, 44, 88, 176, 352],
    [13, 26, 52, 104, 208],
    [15, 30, 60, 120, 240],
]


def need(b, why):
    if not b:
        raise SystemExit('REJECT ' + why)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def build(spec):
    """-> (nrows, ncols, Z, columns: list of sorted row lists, info dict)"""
    if spec['family'] == 'tanner155':
        Z = 31
        S = [[pow(2, j, Z) * pow(5, i, Z) % Z for j in range(5)] for i in range(3)]
        base = [(i, j, S[i][j]) for i in range(3) for j in range(5)]
        R, Cb = 3, 5
        info = {'shifts': S}
    elif spec['family'] == '5gnr':
        T = locate(spec['tables']).read_bytes()
        need(sha(T) == spec['tables_sha256'], 'table hash')
        tab = json.loads(T)[spec['bg']]
        Z = spec['Z']
        ils = [s for s, L in enumerate(LS) if Z in L]
        need(len(ils) == 1, 'Z not a 5G lifting size')
        ils = ils[0]
        R0, C0 = (46, 68) if spec['bg'] == 'BG1' else (42, 52)
        need(len(tab) == (316 if spec['bg'] == 'BG1' else 197), 'table entry count')
        need(
            len({(i, j) for i, j, _ in tab}) == len(tab)
            and all(0 <= i < R0 and 0 <= j < C0 for i, j, _ in tab),
            'table range',
        )
        if spec['layers'] == 'all':
            R, Cb = R0, C0
        else:
            jl = int(spec['layers'])
            need(4 <= jl <= R0, 'layers')
            R = jl
            Cb = (22 if spec['bg'] == 'BG1' else 10) + jl
        base = [(i, j, V[ils] % Z) for i, j, V in tab if i < R and j < Cb]
        info = {'iLS': ils}
    elif spec['family'] == 'qcbase':
        T = locate(spec['codes']).read_bytes()
        need(sha(T) == spec['codes_sha256'], 'codes file hash')
        c = json.loads(T)[spec['code']]
        Z = c['Z']
        B = c['base']
        R = len(B)
        Cb = len(B[0])
        need(
            all(len(r) == Cb for r in B) and all(-1 <= v < Z for r in B for v in r),
            'base matrix range',
        )
        base = [(i, j, B[i][j]) for i in range(R) for j in range(Cb) if B[i][j] >= 0]
        info = {'std': c.get('std'), 'rate': c.get('rate')}
    elif spec['family'] == 'punct5gnr':
        if str(HERE) not in sys.path:
            sys.path.insert(0, str(HERE))
        import punct

        T = locate(spec['tables']).read_bytes()
        need(sha(T) == spec['tables_sha256'], 'table hash')
        tab = json.loads(T)[spec['bg']]
        Z = spec['Z']
        ils = [s for s, L in enumerate(LS) if Z in L]
        need(len(ils) == 1, 'Z not a 5G lifting size')
        ils = ils[0]
        jl = int(spec['layers'])
        R = jl
        Cb = (22 if spec['bg'] == 'BG1' else 10) + jl
        P = spec['punctured_blocks']
        need(P == [0, 1], 'only the standard left puncturing of blocks 0,1 is supported')
        ent = [(i, j, V[ils] % Z) for i, j, V in tab if i < R and j < Cb]
        rows, keep = punct.build_punctured(ent, R, Cb, Z, P)
        cols = [[] for _ in range(len(keep) * Z)]
        for ri, r in enumerate(rows):
            for c in r:
                cols[c].append(ri)
        full = [[] for _ in range(Cb * Z)]
        for i, j, s in ent:
            for t in range(Z):
                full[j * Z + (t + s) % Z].append(i * Z + t)
        info = {
            'iLS': ils,
            'punctured_blocks': P,
            'kept_blocks': keep,
            'dimC_full': Cb * Z - rank2(R * Z, full),
            'punct_sha256': sha(Path(punct.__file__).read_bytes()),
            'full_columns': full,
            'full_rows': R * Z,
        }
        return len(rows), len(keep) * Z, Z, [sorted(c) for c in cols], info
    else:
        need(False, 'family')
    cols = [[] for _ in range(Cb * Z)]
    for i, j, s in base:
        for t in range(Z):
            cols[j * Z + (t + s) % Z].append(i * Z + t)
    cols = [sorted(c) for c in cols]
    return R * Z, Cb * Z, Z, cols, info


def rank2(nr, cols):
    piv = {}
    r = 0
    for c in cols:
        v = 0
        for d in c:
            v |= 1 << d
        while v:
            b = v.bit_length() - 1
            if b in piv:
                v ^= piv[b]
            else:
                piv[b] = v
                r += 1
                break
    return r


def symmetry(nr, nc, Z, cols):
    """Check the block-cyclic shift is an automorphism of H; return orbit keys and least roots."""
    sc = lambda c: (c // Z) * Z + (c % Z + 1) % Z
    sr = lambda d: (d // Z) * Z + (d % Z + 1) % Z
    byc = {i: tuple(c) for i, c in enumerate(cols)}
    for i, c in enumerate(cols):
        need(tuple(sorted(sr(d) for d in c)) == byc[sc(i)], 'shift is not an automorphism')
    seen = [-1] * nc
    roots = []
    for c in range(nc):
        if seen[c] >= 0:
            continue
        k = len(roots)
        roots.append(c)
        x = c
        while seen[x] < 0:
            seen[x] = k
            x = sc(x)
    return seen, roots


def matrix_bytes(nr, nc, cols):
    return (
        f'{nr} 0 {nc}\n'
        + ''.join('0 ' + ' '.join(map(str, [len(c)] + c)) + '\n' for c in cols)
    ).encode()


def order_bytes(nc, keys, roots):
    return (
        f'{nc} {len(roots)}\n'
        + ' '.join(map(str, keys))
        + '\n'
        + ' '.join(map(str, roots))
        + '\n'
    ).encode()


def claim(spec, cap):
    nr, nc, Z, cols, info = build(spec)
    rk = rank2(nr, cols)
    keys, roots = symmetry(nr, nc, Z, cols)
    if 'expect' in spec:
        need(spec['expect'] == {'n': nc, 'k': nc - rk}, 'stated dimensions differ: ' + str({'n': nc, 'k': nc - rk}))
    mat = matrix_bytes(nr, nc, cols)
    order = order_bytes(nc, keys, roots)
    extra = {}
    if spec['family'] == 'punct5gnr':
        pc = [info['full_columns'][b * Z + t] for b in info['punctured_blocks'] for t in range(Z)]
        rkP = rank2(info['full_rows'], pc)
        extra = {
            'punctured': True,
            'rank_H_P': rkP,
            'punctured_columns': len(pc),
            'dual_exact': (nc - rk) == info['dimC_full'] and rkP == len(pc),
            'punct_sha256': info['punct_sha256'],
            'dimC_full': info['dimC_full'],
        }
    c = {
        'mode': 'classical-nonzero-codeword',
        'spec': spec,
        'n': nc,
        'rows': nr,
        'rank': rk,
        'k': nc - rk,
        'cap': cap,
        **extra,
        'matrix_sha256': sha(mat),
        'order_sha256': sha(order),
        'symmetry': 'block-cyclic Z_%d' % Z,
        'roots': roots,
    }
    c['claim_token'] = sha(json.dumps(c, sort_keys=True, separators=(',', ':')).encode())
    return mat, order, c, cols


def verify(spec, manifest, cap, threads, cores):
    kbin = os.environ.get('CL_KERNEL') or os.environ.get('FFDIST_CL_CHECK') or str(HERE / 'cl_check')
    need(
        Path(kbin).is_file(),
        f'classical chunk kernel not found at {kbin}; set CL_KERNEL or use bin/ffdist direct --classical',
    )
    checker_sha = sha(Path(kbin).read_bytes())
    mat, order, c, cols = claim(spec, cap)
    mp = Path(manifest).resolve()
    m = json.loads(mp.read_text())
    need(set(m) == {'claim', 'chunks'} and m['claim'] == c, 'manifest claim differs from independently derived claim')
    ch = m['chunks']
    need([x.get('root_position') for x in ch] == list(range(len(c['roots']))), 'missing/extra/reordered roots')
    for i, x in enumerate(ch):
        need(
            set(x) == {'root_position', 'root', 'file', 'sha256', 'nodes'}
            and x['root'] == c['roots'][i]
            and x['file'] == f'root_{i:03d}.trace.gz',
            'chunk schema',
        )
    with tempfile.TemporaryDirectory(prefix='cl_checked_') as tmp:
        mf = Path(tmp) / 'matrix.hl'
        of = Path(tmp) / 'order.txt'
        mf.write_bytes(mat)
        of.write_bytes(order)

        def one(ix):
            i, x = ix
            p = mp.parent / x['file']
            h = hashlib.sha256()
            with p.open('rb') as f:
                while b := f.read(1 << 20):
                    h.update(b)
            need(h.hexdigest() == x['sha256'], 'proof hash mismatch')
            core = cores[i % len(cores)]
            r = subprocess.run(
                ['taskset', '-c', str(core), kbin, str(mf), str(cap), str(of), str(i), c['claim_token'], str(p)],
                capture_output=True,
                text=True,
            )
            need(r.returncode == 0, 'kernel rejection root %d: %s' % (i, r.stderr.strip()))
            o = json.loads(r.stdout)
            need(
                o['status'] == 'CHUNK_VERIFIED'
                and o['cap'] == cap
                and o['root'] == x['root']
                and o['nodes'] == x['nodes'],
                'kernel result mismatch',
            )
            return o

        with ThreadPoolExecutor(max_workers=threads) as pool:
            res = list(pool.map(one, enumerate(ch)))
    return {
        'status': 'FULL_LOWER_BOUND_VERIFIED',
        'distance_at_least': cap + 1,
        'claim': c,
        'root_checks': res,
        'nodes': sum(o['nodes'] for o in res),
        'checker_sha256': checker_sha,
        'companion_sha256': sha(Path(__file__).read_bytes()),
    }


def witness(spec, wpath):
    nr, nc, Z, cols, info = build(spec)
    w = json.loads(Path(wpath).read_text())
    sup = w['support']
    if spec['family'] == 'punct5gnr':
        keep = info['kept_blocks']
        full = info['full_columns']
        fullsup = [keep[x // Z] * Z + x % Z for x in sup] + list(w['punctured_support'])
        need(all(x // Z in info['punctured_blocks'] for x in w['punctured_support']), 'punctured support outside punctured blocks')
        s = set()
        for x in fullsup:
            s ^= set(full[x])
        need(not s and sup, 'not a codeword of the full code with nonzero kept part')
    need(len(set(sup)) == len(sup) and all(0 <= x < nc for x in sup) and sup, 'support')
    s = set()
    for x in sup:
        s ^= set(cols[x])
    need(not s, 'not a codeword')
    return {
        'status': 'UPPER_WITNESS_VERIFIED',
        'distance_at_most': len(sup),
        'n': nc,
        'support': sorted(sup),
        'companion_sha256': sha(Path(__file__).read_bytes()),
    }


if __name__ == '__main__':
    a = argparse.ArgumentParser()
    a.add_argument('spec')
    a.add_argument('--verify')
    a.add_argument('--witness')
    a.add_argument('--emit')
    a.add_argument('--cap', type=int)
    a.add_argument('--threads', type=int, default=1)
    a.add_argument('--core', default='0')
    a.add_argument('--out')
    x = a.parse_args()
    spec = json.loads(Path(x.spec).read_text())
    if x.emit:
        mat, order, c, _ = claim(spec, x.cap)
        d = Path(x.emit)
        d.mkdir(parents=True, exist_ok=True)
        (d / 'matrix.hl').write_bytes(mat)
        (d / 'order.txt').write_bytes(order)
        (d / 'claim.json').write_text(json.dumps(c, indent=1))
        print(json.dumps({k: c[k] for k in ('n', 'rows', 'rank', 'k', 'cap', 'claim_token')} | {'roots': len(c['roots'])}))
    else:
        r = verify(spec, x.verify, x.cap, x.threads, [int(v) for v in x.core.split(',')]) if x.verify else witness(spec, x.witness)
        Path(x.out).write_text(json.dumps(r, indent=1) + '\n')
        print(json.dumps({k: v for k, v in r.items() if k not in ('claim', 'root_checks')}))
