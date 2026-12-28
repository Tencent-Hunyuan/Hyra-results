import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
"""Certificate / decision transfer between two circuits by a checked matrix equivalence.

Given a reference circuit R (e.g. a third-party Relay file or a circuit with third-party observables) whose projected merged matrix
(H_R, L_R) carries a lower bound (a FULL_LOWER_BOUND_VERIFIED certificate, or an audited decision), and our own circuit C with
projected merged matrix (H_C, L_C) (both from generic_algebra.derive with the same selection rule and all observables):
 (0) the reference verified JSON is bound by a pinned sha256 (--cert-sha256); its evidence level is carried to the output;
     optional --reverify-manifest re-runs prod_check on every reference chunk (trivial-group certificates);
 (1) [certificate mode] the certificate's claim.source_sha256 == sha(R) and its claim.matrix_sha256 == sha(derive(R)) byte for byte,
     i.e. the certified matrix is exactly the projection of R;
 (2) the detector count is equal and there is a bijection f between the merged columns of R and C that preserves the detector set;
 (3) there are M (k_C x k_R, invertible over GF(2)) and N (k_C x nd) with L_C f(c) = M L_R c + N H c for every column c.
Then for every x with H x = 0: L_C x = M L_R x, which is nonzero iff L_R x is, with |x| preserved by f. So "no x with Hx=0,
L x != 0, |x| <= W" holds for C iff it holds for R, and the projection argument of generic_algebra lifts it to circuit C.
M, N are solved from the columns (Gaussian elimination over GF(2)), then (2)-(3) are verified on EVERY column.
usage: transfer_check.py --ref R.stim --ref-sha S --target C.stim --target-sha S --select Z|X|all --ref-evidence L-cert|L-audit|L-2lvl
       [--cert VERIFIED.json --cert-sha256 SHA [--reverify-manifest MANIFEST]] --out OUT.json"""
import json, argparse, hashlib
from production_algebra import need, sha
from generic_algebra import derive

def parse(m):
    t = m.decode().split('\n'); nd, no, nc = map(int, t[0].split()); cols = []
    for l in t[1:1 + nc]:
        v = list(map(int, l.split())); cols.append((frozenset(v[2:]), v[0]))
    return nd, no, cols

def solve_row(eqs, nvar):
    """eqs: list of (coefficient bitmask over nvar unknowns, rhs bit). Returns one solution bitmask or None."""
    piv = {}
    for a, r in eqs:
        while a:
            k = a.bit_length() - 1
            if k not in piv: piv[k] = (a, r); break
            pa, pr = piv[k]; a ^= pa; r ^= pr
        else:
            if r: return None
    x = 0
    for k in sorted(piv):
        a, r = piv[k]; rest = a & ~(1 << k)
        x |= (r ^ (bin(rest & x).count('1') & 1)) << k
    return x

def check(ref, ref_sha, target, target_sha, select, ref_evidence, cert=None, cert_sha=None, reverify_manifest=None):
    spec = lambda p, s: dict(label='transfer', source=p, source_sha256=s, select=select, observable_mask=-1, sources_sha256='0' * 64)
    import stim
    kR = stim.Circuit.from_file(ref).num_observables; kC = stim.Circuit.from_file(target).num_observables
    mR, _, cR, eR = derive(dict(spec(ref, ref_sha), observable_mask=(1 << kR) - 1), 1)
    mC, _, cC, eC = derive(dict(spec(target, target_sha), observable_mask=(1 << kC) - 1), 1)
    need(ref_evidence != 'L-cert' or cert is not None, 'reference evidence L-cert requires --cert (fail closed)')
    out = {'ref_sha256': ref_sha, 'target_sha256': target_sha, 'select': select, 'ref_matrix_sha256': cR['matrix_sha256'], 'target_matrix_sha256': cC['matrix_sha256'],
           'transfer_check_sha256': hashlib.sha256(open(__file__, 'rb').read()).hexdigest()}
    if cert is not None:
        need(ref_evidence == 'L-cert', 'a certificate implies reference evidence L-cert')
        raw = open(cert, 'rb').read(); need(cert_sha is not None and hashlib.sha256(raw).hexdigest() == cert_sha, 'verified JSON does not match the pinned --cert-sha256 (bind the result by sha)')
        v = json.loads(raw); need(v['status'] == 'FULL_LOWER_BOUND_VERIFIED', 'certificate status')
        need(v['claim']['source_sha256'] == ref_sha, 'certificate source is not the reference circuit')
        need(v['claim']['matrix_sha256'] == cR['matrix_sha256'], 'certified matrix != projection of the reference circuit')
        out.update(certificate=cert, certificate_sha256=cert_sha, cap=v['cap'], distance_at_least=v['distance_at_least'])
        if reverify_manifest is not None:   # optional deep mode: re-run prod_check on every reference chunk against the re-derived matrix
            from verify_production import validate_manifest, file_sha
            from production_algebra import PROD_CHECK
            import subprocess, tempfile, pathlib
            mp = pathlib.Path(reverify_manifest).resolve(); man = json.load(open(mp)); need(man['claim'] == v['claim'], 'manifest claim != certified claim')
            chunks = validate_manifest(man, v['claim'])
            need(v['claim']['symmetry_order'] == 1, 'deep mode re-derives only trivial-group orders; use the family verifier for symmetric certificates')
            with tempfile.TemporaryDirectory() as td:
                mat = pathlib.Path(td) / 'm'; mat.write_bytes(mR); keys = list(range(len(v['claim']['roots'])))
                of = pathlib.Path(td) / 'o'; of.write_text(f"{len(keys)} {len(keys)}\n" + ' '.join(map(str, keys)) + '\n' + ' '.join(map(str, keys)) + '\n')
                for c in chunks:
                    need(file_sha(mp.parent / c['file']) == c['sha256'], 'reference chunk sha')
                    p = subprocess.run([str(PROD_CHECK), str(mat), str(v['cap']), str(of), str(c['root_position']), v['claim']['claim_token'], str(mp.parent / c['file'])], capture_output=True, text=True)
                    need(p.returncode == 0, 'reference chunk rejected: ' + p.stderr)
            out['reference_reverified'] = len(chunks)
    ndR, _, colsR = parse(mR); ndC, _, colsC = parse(mC); need(ndR == ndC, 'detector count differs'); nd = ndR
    need(len(colsR) == len(colsC), 'merged column count differs')
    byR, byC = {}, {}
    for D, o in colsR: byR.setdefault(D, []).append(o)
    for D, o in colsC: byC.setdefault(D, []).append(o)
    need(set(byR) == set(byC) and all(len(byR[D]) == len(byC[D]) for D in byR), 'detector-set multisets differ (no D-preserving bijection)')
    # equations from columns with a unique detector set: unknown per target bit r: a (kR bits) | b (nd bits) << kR
    uniq = [D for D in byR if len(byR[D]) == 1]
    def coef(D, o): return o | (sum(1 << d for d in D) << kR)
    M = []; N = []
    for r in range(kC):
        x = solve_row([(coef(D, byR[D][0]), byC[D][0] >> r & 1) for D in uniq], kR + nd)
        need(x is not None, f'no linear observable map for target bit {r}'); M.append(x & ((1 << kR) - 1)); N.append(x >> kR)
    def image(D, o):
        return sum((((bin(M[r] & o).count('1') + bin(N[r] & sum(1 << d for d in D)).count('1')) & 1) << r) for r in range(kC))
    for D in byR: need(sorted(image(D, o) for o in byR[D]) == sorted(byC[D]), 'observable map fails on some column')
    # M invertible (kC == kR and full rank)
    need(kC == kR, 'observable counts differ'); piv = {}
    for row in M:
        a = row
        while a:
            k = a.bit_length() - 1
            if k not in piv: piv[k] = a; break
            a ^= piv[k]
        need(a != 0, 'observable map M is singular')
    out.update(status='TRANSFER_VERIFIED', reference_evidence=ref_evidence, transferred_evidence=('L-cert-transfer' if ref_evidence == 'L-cert' else ref_evidence), columns=len(colsR), detectors=nd, observables=kC, duplicate_detector_sets=len(byR) - len(uniq),
               M=[format(r, f'0{kR}b') for r in M], N_nonzero_rows=sum(1 for r in N if r),
               statement=('the projected merged matrices of reference and target are equivalent (D-preserving column bijection, invertible '
                          'observable map modulo detector rows); any lower bound for the reference matrix holds for the target circuit'))
    return out

if __name__ == '__main__':
    p = argparse.ArgumentParser(); p.add_argument('--ref', required=True); p.add_argument('--ref-sha', required=True); p.add_argument('--target', required=True)
    p.add_argument('--target-sha', required=True); p.add_argument('--select', required=True, choices=['Z', 'X', 'all']); p.add_argument('--cert'); p.add_argument('--cert-sha256'); p.add_argument('--reverify-manifest')
    p.add_argument('--ref-evidence', required=True, choices=['L-cert', 'L-audit', 'L-2lvl']); p.add_argument('--out', required=True)
    a = p.parse_args(); r = check(a.ref, a.ref_sha, a.target, a.target_sha, a.select, a.ref_evidence, a.cert, a.cert_sha256, a.reverify_manifest)
    json.dump(r, open(a.out, 'w'), indent=1); print(r['status'], r.get('cap'), r['columns'], 'dup-D', r['duplicate_detector_sets'], 'M', r['M'][:3])
