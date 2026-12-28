"""Second, independent implementation of the CDLT2 chunk checker (Python).

Written from cert/SPEC.md, not translated from prod_check.cpp. It has the same
command line and the same output contract as prod_check, so the two kernels can
be run side by side (N-version checking) and every mutation can be judged by
both. Slower (pure Python); intended for small and medium chunks.

usage: ref_check.py expected_matrix expected_cap checked_order root_position claim_token proof.gz [--classical]

--classical checks cl_check rules (CDLC1): no logical rows, any zero syndrome rejects (a nonzero codeword),
no 'C' leaf. The mode is chosen by the caller, never by the proof.

Known difference from prod_check: ref_check accepts only plain decimal digits in the matrix and
order files, while C++ `>>` also accepts e.g. '+5'. An uppercase hex claim token is rejected by both, with
different messages. The two kernels can therefore disagree only on hand-edited input files; the companion
always generates plain digits.
"""
import json
import struct
import sys
import time
import zlib

sys.setrecursionlimit(10000)


class Reject(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Reject(why)


def strict_gunzip(path):
    """Exactly one gzip member, CRC/length verified, no trailing bytes."""
    with open(path, 'rb') as f:
        data = f.read()
    d = zlib.decompressobj(wbits=31)
    try:
        out = d.decompress(data) + d.flush()
    except zlib.error as e:
        raise Reject('invalid gzip: ' + str(e))
    need(d.eof, 'truncated gzip')
    need(not d.unused_data, 'trailing compressed data/member')
    return out


def tokens_of(path):
    with open(path) as f:
        return f.read().split()


def parse_uint(tok, why):
    need(tok.isdigit(), why)
    return int(tok)


def load_matrix(path):
    toks = tokens_of(path)
    need(len(toks) >= 3, 'matrix header')
    nd, no, nc = (parse_uint(t, 'matrix header') for t in toks[:3])
    need(nd < 65536 and no <= 64, 'matrix limits')
    i = 3
    cols, labels = [], []
    for _ in range(nc):
        need(i + 2 <= len(toks), 'column')
        mask = parse_uint(toks[i], 'mask')
        deg = parse_uint(toks[i + 1], 'degree')
        need(mask < (1 << no) if no < 64 else mask < (1 << 64), 'logical mask width')
        need(deg <= nd and i + 2 + deg <= len(toks), 'column')
        ds = [parse_uint(t, 'detector') for t in toks[i + 2:i + 2 + deg]]
        need(all(d < nd for d in ds) and len(set(ds)) == len(ds), 'detector')
        cols.append(ds)
        labels.append(mask)
        i += 2 + deg
    need(i == len(toks), 'extra matrix tokens')
    return nd, no, cols, labels


def load_order(path, nc):
    toks = tokens_of(path)
    need(len(toks) >= 2, 'order header')
    n2, nr = parse_uint(toks[0], 'order header'), parse_uint(toks[1], 'order header')
    need(n2 == nc and 1 <= nr <= nc and len(toks) == 2 + nc + nr, 'order header')
    keys = [parse_uint(t, 'orbit key') for t in toks[2:2 + nc]]
    roots = [parse_uint(t, 'root list') for t in toks[2 + nc:]]
    need(all(k < nr for k in keys), 'orbit key')
    need(len(set(roots)) == nr and all(r < nc and keys[r] == i for i, r in enumerate(roots)), 'root list')
    return keys, roots


def check(matrix, cap, order, position, token, proof, classical=False):
    nd, no, cols, labels = load_matrix(matrix)
    if classical:   # cl_check (CDLC1): plain parity-check matrix, no logical rows
        need(no == 0 and not any(labels), 'classical matrix must carry zero logical masks')
    nc = len(cols)
    need(1 <= cap < 255 and len(token) == 64, 'claim/cap')
    keys, roots = load_order(order, nc)
    need(0 <= position < len(roots), 'root position')
    root = roots[position]
    data = strict_gunzip(proof)
    head = struct.Struct('<5sHIIIIII32s')
    need(len(data) >= head.size, 'truncated proof')
    magic, w, h_nd, h_no, h_nc, h_nr, h_pos, h_root, h_token = head.unpack_from(data, 0)
    need(magic == (b'CDLC1' if classical else b'CDLT2'), 'wrong magic')
    need((w, h_nd, h_no, h_nc, h_nr, h_pos, h_root) == (cap, nd, no, nc, len(roots), position, root),
         'claim/root header mismatch')
    need(h_token.hex() == token, 'claim token mismatch')

    incident = [[] for _ in range(nd)]
    for c, ds in enumerate(cols):
        for d in ds:
            incident[d].append(c)
    avail = bytearray(nc)
    for c in range(nc):
        avail[c] = c != root and keys[c] >= keys[root]
    odd = bytearray(nd)
    state = {'odd': 0, 'logical': 0, 'pos': head.size, 'nodes': 0}

    def toggle(c):
        for d in cols[c]:
            odd[d] ^= 1
            state['odd'] += 1 if odd[d] else -1
        state['logical'] ^= labels[c]

    def take(n):
        p = state['pos']
        need(p + n <= len(data), 'truncated proof')
        state['pos'] = p + n
        return int.from_bytes(data[p:p + n], 'little')

    def node(weight):
        state['nodes'] += 1
        need(1 <= weight <= cap, 'weight out of range')
        zero = state['odd'] == 0
        if classical:   # the selected set is nonempty, so a zero syndrome is a codeword of weight <= cap
            need(not zero, 'codeword counterexample')
        need(not (zero and state['logical']), 'logical counterexample')
        op = chr(take(1))
        if op == 'C' and not classical:
            need(zero and state['logical'] == 0, 'invalid closed leaf')
        elif op == 'W':
            need(not zero and weight == cap, 'invalid budget leaf')
        elif op == 'D':
            d = take(2)
            need(d < nd and odd[d], 'dead detector not odd')
            need(not any(avail[c] for c in incident[d]), 'dead detector has available column')
        elif op == 'P':
            count = take(1)
            dets = [take(2) for _ in range(count)]
            need(count > cap - weight, 'insufficient packing')
            need(len(set(dets)) == count, 'repeated packing detector')
            need(all(d < nd and odd[d] for d in dets), 'packing detector not odd')
            used = set()
            for d in dets:
                hood = {c for c in incident[d] if avail[c]}
                need(not (hood & used), 'overlapping packing neighborhoods')
                used |= hood
        elif op == 'B':
            need(not zero and weight < cap, 'invalid branching state')
            d = take(2)
            need(d < nd and odd[d], 'branch detector not odd')
            choices = [c for c in incident[d] if avail[c]]
            need(choices, 'empty branch must use dead leaf')
            for c in choices:
                avail[c] = 0
                toggle(c)
                node(weight + 1)
                toggle(c)
            for c in choices:
                avail[c] = 1
        else:
            raise Reject('unknown proof opcode')

    start = time.monotonic()
    toggle(root)
    node(1)
    need(chr(take(1)) == 'E', 'missing footer')
    need(take(8) == state['nodes'], 'wrong node count')
    need(state['pos'] == len(data), 'trailing proof bytes')
    return {'status': 'CHUNK_VERIFIED', 'cap': cap, 'root_position': position, 'root': root,
            'nodes': state['nodes'], 'seconds': time.monotonic() - start}


def main(argv):
    try:
        classical = len(argv) == 8 and argv[7] == '--classical'
        need(len(argv) == 7 or classical, 'usage: ref_check.py matrix cap order root_position claim_token proof.gz [--classical]')
        need(argv[2].isdigit() and argv[4].isdigit(), 'cap/position')
        r = check(argv[1], int(argv[2]), argv[3], int(argv[4]), argv[5], argv[6], classical)
    except (Reject, OSError, UnicodeDecodeError) as e:
        print('REJECT', e, file=sys.stderr)
        return 2
    print(json.dumps(r))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
