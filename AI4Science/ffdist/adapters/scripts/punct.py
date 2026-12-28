"""Punctured QC-LDPC codes by algebraic elimination over F2[x]/(x^Z - 1).

C' = { c_U : exists c_P with H_P c_P + H_U c_U = 0 } (puncture the block set P).
Its dual is spanned by { y H_U : y H_P = 0 }, generated from 2x2 minors of the
|P| = 2 punctured block columns while preserving block-cyclic symmetry.
"""
import itertools
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def polymul(a, b, Z):
    out = set()
    for x in a:
        for y in b:
            out ^= {(x + y) % Z}
    return out


def build_punctured(base_entries, R, Cb, Z, P):
    """base_entries: list (i,j,s). Returns (rows as sorted column lists over kept columns, kept block list)."""
    E = {(i, j): s for i, j, s in base_entries}
    mono = lambda i, j: {E[(i, j)]} if (i, j) in E else set()
    keep = [j for j in range(Cb) if j not in P]
    assert len(P) == 2
    p0, p1 = P
    gens = []
    for i, j in itertools.combinations(range(R), 2):
        a, b, c, d = mono(i, p0), mono(i, p1), mono(j, p0), mono(j, p1)
        det = polymul(a, d, Z) ^ polymul(b, c, Z)
        if not det:
            continue
        for k in range(R):
            if k in (i, j):
                continue
            hk0, hk1 = mono(k, p0), mono(k, p1)
            coef = {k: det, i: polymul(hk0, d, Z) ^ polymul(hk1, c, Z), j: polymul(hk0, b, Z) ^ polymul(hk1, a, Z)}
            gens.append(coef)
    rows = []
    seen = set()
    for coef in gens:
        orbit = []
        for t in range(Z):
            row = set()
            for r, cf in coef.items():
                for e in cf:
                    for bj in keep:
                        if (r, bj) in E:
                            u = (t + e) % Z
                            row ^= {(keep.index(bj)) * Z + (u + E[(r, bj)]) % Z}
            orbit.append(tuple(sorted(row)))
        key = min(orbit)
        if key in seen or not orbit[0]:
            continue
        seen.add(key)
        rows.extend(orbit)
    return rows, keep


def lift(full_columns, Z, kept_blocks, punctured_blocks, support_kept):
    """Complete a punctured-code word to a full-code codeword by GF(2) elimination on punctured columns."""
    s = 0
    for x in support_kept:
        for d in full_columns[kept_blocks[x // Z] * Z + x % Z]:
            s ^= 1 << d
    pcols = [b * Z + t for b in punctured_blocks for t in range(Z)]
    piv = {}
    for idx, c in enumerate(pcols):
        v = sum(1 << d for d in full_columns[c])
        comb = 1 << idx
        while v:
            b = v.bit_length() - 1
            if b in piv:
                pv, pc = piv[b]
                v ^= pv
                comb ^= pc
            else:
                piv[b] = (v, comb)
                break
    comb = 0
    while s:
        b = s.bit_length() - 1
        if b not in piv:
            return None
        pv, pc = piv[b]
        s ^= pv
        comb ^= pc
    return [pcols[i] for i in range(len(pcols)) if comb >> i & 1]


if __name__ == '__main__':
    import cl_companion as CC

    tab = json.load(open(sys.argv[1]))['BG1']
    Z = int(sys.argv[2])
    layers = int(sys.argv[3])
    ils = 1
    R = layers
    Cb = 22 + layers
    ent = [(i, j, V[ils] % Z) for i, j, V in tab if i < R and j < Cb]
    rows, keep = build_punctured(ent, R, Cb, Z, [0, 1])
    nr = len(rows)
    nc = len(keep) * Z
    cols = [[] for _ in range(nc)]
    for ri, r in enumerate(rows):
        for c in r:
            cols[c].append(ri)
    rk = CC.rank2(nr, cols)
    Hf = [[] for _ in range(Cb * Z)]
    for i, j, s in ent:
        for t in range(Z):
            Hf[j * Z + (t + s) % Z].append(i * Z + t)
    dimC = Cb * Z - CC.rank2(R * Z, Hf)
    print(
        json.dumps(
            {
                'Z': Z,
                'layers': layers,
                'nprime': nc,
                'rows': nr,
                'rank': rk,
                'dim_from_Hprime': nc - rk,
                'dimC': dimC,
                'exact': nc - rk == dimC,
                'row_weight_max': max(len(r) for r in rows),
                'row_weight_min': min(len(r) for r in rows),
            }
        )
    )
