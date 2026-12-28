"""ffdist_frontdoor: user front door for the FFDist certificate resource.

    python3 ffdist_frontdoor.py query        --data DIR [filters] [--format tsv|json|ids]
    python3 ffdist_frontdoor.py verify-record --data DIR ID [--out R.json]          re-verify one record end to end
    python3 ffdist_frontdoor.py verify-set   --data DIR --set NAME [--limit N] --out R.json

DIR is a data root laid out like the release bundle (dataset/records/..., cert/..., gen488/..., classical/...). --data may be given
several times (searched in order), e.g. the bundle plus a directory of regenerated traces. CD_DATA may hold a ':'-separated list.
Record paths are resolved by their logical project-relative path: relative paths (and optional $FFDIST_STRIP_PREFIXES) are mapped onto the data roots; absolute and '..' paths are rejected. Pinned inputs that this
package ships itself (PACKAGE_FILES) are read from the package. Containment is logical by default: symlinks inside a data root are
followed and may resolve outside it (the release staging is a symlink tree); soundness rests on the sha256 pins, not on location.
With --strict-containment (or CD_STRICT_CONTAINMENT=1) every resolved file must lie, after resolving symlinks, under a data root
or the package itself; use it with a materialised bundle.

verify-record never trusts the record or any producer output. It
  0. checks the record's own consistency first (check_schema): integer bounds, lower <= upper, exact == (lower == upper), an upper
     bound needs upper evidence and a witness of exactly that weight, a certified bound needs a 64-hex claim token and an int cap,
     sector.basis in {X, Z}, sector.observable_mask a positive integer (only transfer records may omit it = all observables);
  1. reads the record's circuit bytes from the data root and checks circuit.sha256;
  2. runs the reviewed adapter for the record's certificate family (the adapter re-derives the claim from the pinned circuit and
     checks every trace chunk with prod_check / cl_check);
  3. lower binding: FULL_LOWER_BOUND_VERIFIED, adapter claim_token == record claim_token, adapter source == record circuit,
     distance_at_least == cap + 1 == record lower bound, certified detector selection == record selection, certified observable
     mask == record mask, and (c488) the selected detector ids == sector.kept_detector_ids;
  4. upper checks, if the record states an upper bound: Stim-free check of the inline full-DEM signatures (demgen) with
     weight == upper, plus, for upper_level 'replayed', the p=1 physical replay with real Stim (subprocess). Classical: codeword.
Verdicts: lower_verdict and upper_verdict are reported separately; the record verdict is VERIFIED only if every component passed,
PARTIAL if the lower bound is VERIFIED but an upper check could not run here, REJECTED on any inconsistency or failure, and
NOT_CHECKED / ERROR / NO_CERTIFICATE otherwise. exact_verified additionally needs exact == true and lower == upper == the
re-derived distance_at_least == every checked witness weight. No missing value is defaulted.
"""
import argparse, glob, multiprocessing, gzip, re, hashlib, io, json, os, subprocess, sys, tarfile, tempfile, time
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = ROOT.parent
ORIGINAL_PREFIXES = tuple(p for p in os.environ.get('FFDIST_STRIP_PREFIXES', '').split(':') if p)
EXTERNAL_TREES = {}
GADGET_FAMILIES = ('surgery', 'nc2026', 'colour_asym')
# logical project paths of files that the checker package ships itself (checked by sha256 wherever they are read)
PACKAGE_FILES = (('cert/production/source/', 'production/source/'), ('classical/specs/', 'classical/specs/'),
                 ('classical/data/', 'classical/data/'), ('paper/colour/family/circuits/', 'production/colour_family/circuits/'))


class NotChecked(Exception):
    """The record cannot be checked here (missing adapter or data); not a rejection of the record."""


def backend(name):
    if name == 'demgen':
        sys.path.insert(0, str(ROOT / 'demgen'))
    sys.path.insert(1, str(ROOT / 'scripts'))
    import stim
    if (name == 'demgen') != stim.__version__.startswith('demgen-'):
        raise SystemExit(f'backend mismatch: imported stim from {stim.__file__}')
    global _STIM
    _STIM = stim
    return stim


def py_script(script, args):
    """argv that runs a package Python script fully isolated (v7.4): 'python -I' (no cwd, script dir, user site or PYTHON* env on
    sys.path); the script's own directory is put on sys.path explicitly. Callers also pass cwd = a private temp directory."""
    script = str(script)
    code = ('import sys, runpy; sys.path.insert(0, %r); sys.argv = [%r] + %r; runpy.run_path(%r, run_name="__main__")'
            % (os.path.dirname(script), script, [str(x) for x in args], script))
    return [sys.executable, '-I', '-c', code]


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha_path(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        while blk := f.read(1 << 22):
            h.update(blk)
    return h.hexdigest()


def contained(q):
    """Under strict containment, refuse a path whose symlink-resolved location is outside every data root and the package."""
    if os.environ.get('CD_STRICT_CONTAINMENT') == '1':
        real = os.path.realpath(q)
        allowed = [os.path.realpath(r) for r in os.environ.get('CD_DATA', '').split(':') if r] + [os.path.realpath(ROOT)]
        if not any(real == a or real.startswith(a + os.sep) for a in allowed):
            raise ValueError(f'REJECT {q} resolves outside the data roots and the package (strict containment): {real}')
    return q


class Data:
    def __init__(self, roots):
        self.roots = [Path(r).resolve() for r in roots]
        if not self.roots:
            raise SystemExit('no data root: use --data DIR or CD_DATA')

    @staticmethod
    def logical(p):
        for pre, loc in list(zip(ORIGINAL_PREFIXES, ('', ''))) + list(EXTERNAL_TREES.items()):
            if p.startswith(pre):
                p = loc + p[len(pre):]
                break
        else:
            if p.startswith('/'):
                raise NotChecked(f'absolute path outside the logical project layout: {p}')
        if p.startswith('/') or '//' in p or '..' in Path(p).parts or p in ('', '.') or str(PurePosixPath(p)) != p.rstrip('/') or p.endswith('/') or '/./' in '/' + p + '/':
            raise ValueError(f'REJECT path is not a plain relative path inside the data roots: {p}')
        return p

    def find(self, p):
        """Logical path -> existing file/dir under the first data root that has it, else None."""
        rel = self.logical(p.split('::')[0])
        for r in self.roots:
            q = r / rel
            if q.exists():
                return contained(q)
        for pre, local in PACKAGE_FILES:      # pinned inputs that this package itself ships (sha-checked by the reader)
            if rel.startswith(pre) and (ROOT / local / rel[len(pre):]).exists():
                return contained(ROOT / local / rel[len(pre):])
        return None

    def need(self, p, what):
        q = self.find(p)
        if q is None:
            raise NotChecked(f'{what} not in any data root: {self.logical(p.split("::")[0])}')
        return q

    def read(self, p):
        """Bytes of a record file reference: plain path, 'archive.tar(.gz)::member', or .gz (uncompressed bytes)."""
        f = self.need(p, 'file')
        if '::' in p:
            with tarfile.open(f) as tf:
                return tf.extractfile(p.split('::', 1)[1]).read()
        b = f.read_bytes()
        return gzip.decompress(b) if str(f).endswith('.gz') else b

    def record_files(self):
        out = []
        for r in self.roots:
            out += [contained(Path(f)) for f in sorted(glob.glob(str(r / 'dataset' / 'records' / '*.jsonl'))) if '_orders' not in os.path.basename(f)]
        return out

    def unique_record_files(self):
        """One file per name: the first data root that has records/NAME.jsonl shadows later roots."""
        seen, out = set(), []
        for f in self.record_files():
            if f.name not in seen:
                seen.add(f.name); out.append(f)
        return out

    @staticmethod
    def _may_hold(fname, sets):
        stem = fname[:-6]
        return any(stem == x or stem.startswith(x + '_') for x in sets)   # e.g. per_order_288.jsonl holds set 'per_order'

    def records(self, sets=None):
        """Records whose 'set' field is in sets (all records if sets is None). A set may span several files."""
        for f in self.unique_record_files():
            if sets and not self._may_hold(f.name, sets):
                continue
            with open(f) as fh:
                for line in fh:
                    r = json.loads(line)
                    if not sets or r.get('set') in sets:
                        yield r

    def record(self, rid):
        """The record whose DECODED id equals rid exactly. Every line of every (unshadowed) records file is decoded; two matches are an error."""
        hits = []
        for f in self.unique_record_files():
            with open(f) as fh:
                for line in fh:
                    if line.strip():
                        r = json.loads(line)
                        if r.get('id') == rid:
                            hits.append((f, r))
        if len(hits) > 1:
            raise SystemExit(f'record id {rid} is not unique: ' + ', '.join(str(f) for f, _ in hits))
        if not hits:
            raise SystemExit(f'record not found: {rid}')
        return hits[0][1]


def family(r):
    """Certificate family of a record (which adapter checks it)."""
    c = r.get('certificate') or {}
    if r.get('kind') == 'code':
        return 'classical'
    if c.get('storage') == 'transfer':
        return 'transfer'
    if str(c.get('adapter', '')).startswith('generic'):
        return 'generic'
    if c.get('claim_format') == 'circuit-distance-matrix-root/1':
        return 'matrix-root'
    vj = Data.logical(c['verified_json']) if c.get('verified_json') else ''
    if vj.startswith('cert/production/'):
        return 'production'
    if vj.startswith('cert/schedules/bb108_'):
        return 'schedule:bb108'
    if vj.startswith('cert/schedules/'):
        f = vj.split('/')[2]
        return 'colour' if f == 'colour' else 'schedule:' + f
    return 'unknown:' + r['set']


def write_tmp(tmp, name, data):
    p = Path(tmp) / name
    p.write_bytes(data)
    return p


def unpack(tar_path, tmp):
    with tarfile.open(tar_path) as tf:
        tf.extractall(tmp, filter='data')


def chunk_dir_of(data, r):
    """Logical chunk location of a record's certificate; records that share a certificate (per_order) borrow the base record's."""
    c = r['certificate']
    if c.get('chunk_dir'):
        return Data.logical(c['chunk_dir'])
    for s in BASE_SETS:
        for x in data.records([s]):
            xc = x.get('certificate') or {}
            if xc.get('verified_json') == c['verified_json'] and xc.get('chunk_dir'):
                return Data.logical(xc['chunk_dir'])
    raise NotChecked(f"certificate storage '{c['storage']}' has no chunk location; see its manifest {c.get('manifest')}")


BASE_SETS = ('bb108', 'gross318', 'production', 'scaleup', 'stage2', 'g2bga', 'nc2026')


def assemble(data, rel, tmp, storage, manifest_name='manifest.json'):
    """Gather the manifest and every chunk it lists under logical directory rel from all data roots (a certificate's manifest
    and its traces may live in different roots, e.g. the bundle and a directory of regenerated traces) into one directory."""
    man = data.find(rel + '/' + manifest_name)
    if man is None:
        raise NotChecked(f"no {manifest_name} for {rel} in any data root (storage '{storage}')")
    m = json.loads(man.read_text()); d = Path(tmp) / ('asm_' + Path(rel).name); d.mkdir()
    (d / manifest_name).write_bytes(man.read_bytes())
    missing = 0
    for ch in m['chunks']:
        if not (isinstance(ch.get('file'), str) and re.fullmatch(r'[A-Za-z0-9_.-]+', ch['file']) and ch['file'] not in ('.', '..')):
            raise ValueError(f"REJECT manifest chunk name {str(ch.get('file'))[:80]!r} is not a plain file name")
        f = data.find(rel + '/' + ch['file'])
        if f is None:
            missing += 1
        else:
            (d / ch['file']).symlink_to(f)
    if missing:
        raise NotChecked(f"{missing} of {len(m['chunks'])} trace chunks of {rel} absent from every data root (storage '{storage}'; "
                         f"regenerate them into a data root, see the certificate's regeneration manifest)")
    return d


def chunks_location(data, r, tmp):
    """Directory holding manifest.json (or gen488 verified.json) and the root chunks of a circuit certificate."""
    c = r['certificate']; rel = chunk_dir_of(data, r)
    if rel.endswith('.tar'):
        p = data.find(rel)
        if p is None:                       # not shipped as a tar: accept the unpacked directory <name>/ (e.g. regenerated)
            return assemble(data, rel[:-4], tmp, c['storage'])
        unpack(p, tmp)
        return Path(tmp) / p.name[:-4]
    if rel.endswith('proofs.tar.gz') or family(r) == 'matrix-root':
        p = data.find(rel)
        if p is None:
            raise NotChecked(f"trace chunks not in any data root (storage '{c['storage']}'): {rel}")
        base = rel if p.is_dir() else str(Path(rel).parent)    # gen488: verified.json + loose traces or proofs.tar.gz in that directory
        vj = data.need(base + '/verified.json', 'gen488 verified.json'); m = json.loads(vj.read_text())
        names = ['proofs.tar.gz'] if m.get('proof_archive') else [ch.get('file') for ch in m.get('chunks', [])]
        d = Path(tmp) / 'asm_matrix_root'; d.mkdir(); (d / 'verified.json').symlink_to(vj)
        for n in names:
            if not (isinstance(n, str) and re.fullmatch(r'[A-Za-z0-9_.-]+', n) and n not in ('.', '..')):
                raise ValueError(f'REJECT certificate file name {str(n)[:80]!r} is not a plain file name')
            f = data.find(base + '/' + n)
            if f is None:
                raise NotChecked(f'{base}/{n} not in any data root')
            (d / n).symlink_to(f)
        return d
    return assemble(data, rel, tmp, c['storage'])


def verify_lower(data, r, tmp, threads):
    """Run the family's reviewed adapter. Returns (result, circuit_bytes or None)."""
    c = r['certificate']; fam = family(r)
    cap = c['cap']
    if fam == 'classical':
        import cl_companion as cl
        spec_ref = r['code']['construction']['spec']
        spec_bytes = data.read(spec_ref['file'])
        if sha_bytes(spec_bytes) != spec_ref['sha256']:
            raise ValueError('REJECT code spec sha256 differs from the record')
        mrel = Data.logical(c['manifest']['file'])
        d = assemble(data, str(Path(mrel).parent), tmp, c['storage'], Path(mrel).name)
        res = cl.verify(json.loads(spec_bytes), str(d / Path(mrel).name), cap, threads, sorted(os.sched_getaffinity(0)))
        return res, None
    data_c = data.read(r['circuit']['file']) if r['circuit'].get('file') else None
    if data_c is None:
        raise NotChecked('record has no circuit file')
    if sha_bytes(data_c) != r['circuit']['sha256']:
        raise ValueError('REJECT circuit bytes differ from circuit.sha256')
    src = write_tmp(tmp, 'circuit.stim', data_c)
    if fam == 'generic':
        import verify_generic
        v = json.loads(data.read(c['verified_json']))
        fam_dir = Path(Data.logical(c['verified_json'])).parts[2]      # cert/schedules/<family>/results/...
        if not re.fullmatch(r'[a-z0-9_]+', fam_dir):            # any family whose SOURCES.json the record pins (user families too)
            raise ValueError(f'REJECT bad generic family name {fam_dir!r}')
        sources = data.find(f'cert/schedules/{fam_dir}/SOURCES.json') or ROOT / 'production/gadgets/cert/schedules' / fam_dir / 'SOURCES.json'
        if not sources.exists():
            raise NotChecked(f'SOURCES.json of {fam_dir} not in any data root')
        raw = sources.read_bytes()
        if sha_bytes(raw) != c['sources_sha256']:
            raise ValueError('REJECT SOURCES.json sha256 differs from the record certificate')
        label = v['claim']['sector']
        sec = [s for s in json.loads(raw)['sectors'] if s['label'] == label]
        if len(sec) != 1:
            raise ValueError('REJECT sector label not unique in SOURCES.json')
        spec = dict(sec[0], source=str(src), sources_sha256=c['sources_sha256'])
        d = chunks_location(data, r, tmp)
        return verify_generic.verify(d / 'manifest.json', spec, cap, threads), data_c
    if fam == 'matrix-root':
        import verify_matrix_root
        spec = dict(source=str(src), source_sha256=r['circuit']['sha256'], select=record_selection(r),
                    observable_mask=record_mask(r, data_c))
        return verify_matrix_root.verify(chunks_location(data, r, tmp), spec, cap, threads), data_c
    if fam == 'colour':
        import verify_color
        v = json.loads(data.read(c['verified_json']))
        d_, basis, A = v['sector']
        return verify_color.verify(chunks_location(data, r, tmp) / 'manifest.json', (int(d_), basis, tuple(A)), cap, threads), data_c
    if fam == 'production':
        name = Path(chunk_dir_of(data, r)).name                              # ibm108X_cap7 / gross_memZ_cap9 / errorX_cap10
        d = chunks_location(data, r, tmp)
        if name.startswith('ibm'):
            import verify_ibm
            return verify_ibm.verify(d / 'manifest.json', name[3:].split('_')[0], cap, threads), data_c
        if name.startswith('gross_mem'):
            import verify_gross
            return verify_gross.verify(d / 'manifest.json', name[9], cap, threads), data_c
        if name.startswith('error'):
            import verify_production
            return verify_production.verify(d / 'manifest.json', name.split('_')[0], cap, min(threads, 4)), data_c
        raise NotChecked(f'unrecognised production certificate {name}')
    if fam == 'transfer':
        return verify_transfer(data, r, src, tmp, threads), data_c
    if fam == 'schedule:bb108':
        # verify_schedule rebuilds the scheduled circuit through Stim APIs the demgen shim does not provide, so this one
        # adapter runs on real Stim (vendored wheel), in a subprocess; its results say so (dem_backend).
        v = json.loads(data.read(c['verified_json']))
        out = Path(tmp) / 'bb108_result.json'
        p = subprocess.run(py_script(ROOT / 'families/bb108/schedules/scripts/verify_schedule.py', [chunks_location(data, r, tmp) / 'manifest.json',
                            src, '--n', v['n'], '--sid', v['candidate_id'], '--basis', v['basis'], '--cap', cap,
                            '--threads', min(max(threads, 1), 6), '--out', out]), capture_output=True, text=True, cwd=tmp)
        if p.returncode:
            if 'No module named' in p.stderr and 'stim' in p.stderr:
                raise NotChecked('the bb108 schedule adapter needs real Stim 1.16 (pip install vendor/wheels/stim-1.16.0-*.whl)')
            raise ValueError('REJECT ' + p.stderr.strip().split('\n')[-1][:300])
        res = json.loads(out.read_text()); res['dem_backend'] = 'stim (required by the bb108 schedule adapter)'
        return res, data_c
    if fam in SCHEDULE_FAMILIES:
        mod, how = SCHEDULE_FAMILIES[fam]
        verify = family_module(fam.split(':')[1], mod).verify
        v = json.loads(data.read(c['verified_json']))
        if how == 'label':
            case = tuple(v['sector'])                                          # [label, basis]; bound to the record via source_sha256
        else:
            case = r['sector']['basis']
        return verify(chunks_location(data, r, tmp) / 'manifest.json', case, cap, threads), data_c
    raise NotChecked(f"no packaged adapter for certificate family '{fam}'")


def verify_transfer(data, r, target, tmp, threads):
    """L-cert-transfer: (1) re-run the packaged transfer_check (matrix equivalence of the reference circuit and the record's
    circuit, and the binding of the reference certificate to the reference circuit), (2) re-verify the reference certificate
    through its own record. Both must pass; the stored transfer JSON is used only to read the selection and reference sha."""
    import transfer_check
    c = r['certificate']
    t = json.loads(data.read(c['transfer']))
    ref = REFERENCE_CIRCUITS().get(t['ref_sha256'])
    if ref is None:
        raise NotChecked(f"reference circuit {t['ref_sha256'][:12]} is not in the package")
    cert = data.need(c['verified_json'], 'reference verified JSON')
    out = transfer_check.check(str(ref), t['ref_sha256'], str(target), r['circuit']['sha256'], t['select'], 'L-cert', str(cert), c['sha256'])
    base = [x for s in ('production', 'gross318') for x in data.records([s])
            if (x.get('certificate') or {}).get('verified_json') == c['verified_json']]
    if len(base) != 1:
        raise NotChecked('reference certificate has no unique base record')
    b = verify_record(data, base[0], None, threads, physical=False, lower_only=True, spot=SPOTS.get(base[0]['certificate']['claim_token']))
    if b.get('lower_verdict') == 'NOT_CHECKED':
        raise NotChecked(f"reference certificate {base[0]['id']}: {b.get('reason')}")
    if b.get('lower_verdict') not in ('VERIFIED', 'SPOT_CHECKED'):
        raise ValueError(f"REJECT reference certificate {base[0]['id']}: {b.get('reason') or b.get('problems')}")
    # the transferred bound is the one the base certificate was re-verified to prove;
    # the transfer record must name exactly the base record's certificate (sha, cap, token)
    bc = base[0]['certificate']; dal = b['lower_check']['distance_at_least']
    stored = json.loads(data.read(c['verified_json']))
    if not b.get('_claim') or json.loads(json.dumps(stored.get('claim'))) != b['_claim']:
        raise ValueError('REJECT the stored verified JSON claim used by the transfer check differs from the re-derived base claim')
    if c['sha256'] != bc['sha256'] or c['cap'] != bc['cap'] or c.get('claim_token') != bc.get('claim_token'):
        raise ValueError('REJECT transfer record does not name its base certificate (sha / cap / claim token differ)')
    if out.get('distance_at_least') != dal or dal != bc['cap'] + 1:
        raise ValueError(f"REJECT transfer bound {out.get('distance_at_least')} != re-verified base bound {dal}")
    return {'status': 'FULL_LOWER_BOUND_VERIFIED' if out['status'] == 'TRANSFER_VERIFIED' else out['status'],
            'distance_at_least': dal, 'claim': {'claim_token': b['lower_check']['claim_token']},
            'source_sha256': r['circuit']['sha256'], 'transfer': {k: out[k] for k in ('status', 'ref_sha256', 'target_sha256', 'select', 'columns', 'M')},
            'reference_record': base[0]['id'], 'reference_check': b['lower_check'], 'nodes': b['lower_check']['nodes'],
            '_spot': b.get('lower_verdict') == 'SPOT_CHECKED'}


_REFS = None
SPOTS = {}      # claim token -> regenerate() result (tier B), filled by verify-spot-set


def REFERENCE_CIRCUITS():
    """sha256 -> package circuit file, for reference circuits of transfers (package-pinned sources only)."""
    global _REFS
    if _REFS is None:
        _REFS = {sha_path(f): f for f in sorted(ROOT.glob('production/source/*.stim')) + sorted(ROOT.glob('families/*/source/*.stim'))}
    return _REFS


SCHEDULE_FAMILIES = {'schedule:scaleup': ('verify_bb', 'label'), 'schedule:stage2': ('verify_bb', 'label'),
                     'schedule:g2bga': ('verify_g2', 'label'), 'schedule:gross318': ('verify_gross318', 'basis')}


def family_module(fam, name):
    """Import families/<fam>/scripts/<name>.py; schedule families reuse module names (bb_algebra), so purge other copies."""
    import importlib
    d = str(ROOT / 'families' / fam / 'scripts')
    for m in ('bb_algebra', 'verify_bb', 'g2_algebra', 'verify_g2', 'gross318_algebra', 'verify_gross318', 'verify_schedule', 'circuit',
              'enumerate_schedules', 'calibration_algebra', 'table1', 'compare'):
        mod = sys.modules.get(m)
        if mod is not None and not str(getattr(mod, '__file__', '')).startswith(d):
            del sys.modules[m]
    while d in sys.path:
        sys.path.remove(d)
    sys.path.insert(0, d)                       # always first, so a family's own module wins over another family's copy
    return importlib.import_module(name)


def check_schema(r):
    """Record-level consistency, checked before any adapter runs. Returns a list of problems."""
    p = []; d = r.get('distance') or {}; lo, up, ex = d.get('lower'), d.get('upper'), d.get('exact')
    if not (lo is None or (type(lo) is int and lo >= 1)) or not (up is None or (type(up) is int and up >= 1)):
        p.append('distance bounds must be positive integers or null')
    elif lo is not None and up is not None and lo > up:
        p.append(f'lower bound {lo} > upper bound {up}')
    if ex is not (lo is not None and lo == up):
        p.append(f'exact flag {ex} != (lower == upper)')
    ev = r.get('evidence') or {}; w = r.get('witness')
    if up is None and ev.get('upper_level') not in ('none', None):
        p.append(f"upper_level {ev.get('upper_level')} without an upper bound")
    if up is not None and ev.get('upper_level') in ('none', None):
        p.append('upper bound without upper evidence')
    if up is not None and (not w or w.get('weight') != up):
        p.append('upper bound without a witness of exactly that weight')
    c = r.get('certificate') or {}
    if ev.get('lower_level') in ('L-cert', 'L-cert-transfer'):
        if not (isinstance(c.get('claim_token'), str) and re.fullmatch(r'[0-9a-f]{64}', c['claim_token'])):
            p.append('certified record without a 64-hex certificate.claim_token')
        if type(c.get('cap')) is not int:
            p.append('certificate.cap missing')
        if (ev.get('lower_level') == 'L-cert-transfer') != (c.get('storage') == 'transfer'):
            p.append('L-cert-transfer iff certificate storage transfer')
        if c.get('storage') == 'transfer' and not isinstance(c.get('transfer'), str):
            p.append('transfer certificate without certificate.transfer')
        if c.get('storage') not in ('shipped', 'dockerdata', 'regenerate', 'transfer'):
            p.append(f"unknown certificate storage {c.get('storage')!r}")
    if r.get('kind') != 'code':
        sec = r.get('sector') or {}
        if sec.get('basis') not in ('X', 'Z'):
            p.append(f"sector.basis {sec.get('basis')!r} is not X or Z")
        m = sec.get('observable_mask', None)
        if m is None and c.get('storage') != 'transfer':
            p.append('sector.observable_mask missing (only transfer records may omit it: they certify all observables)')
        if m is not None and not (type(m) is int and m > 0):
            p.append(f'sector.observable_mask {m!r} is not a positive integer')
    return p


def num_observables(data_c):
    """Number of logical observables of the circuit (parsed by the selected backend: demgen's parser by default)."""
    return _STIM.Circuit(data_c.decode()).num_observables


_STIM = None


def record_mask(r, data_c):
    """The record's observable mask; a transfer record without one means all observables (what transfer_check certifies)."""
    m = (r.get('sector') or {}).get('observable_mask', None)
    if m is None:
        if (r.get('certificate') or {}).get('storage') != 'transfer':
            raise ValueError('REJECT sector.observable_mask missing')
        return (1 << num_observables(data_c)) - 1
    if not (type(m) is int and m > 0):
        raise ValueError(f'REJECT sector.observable_mask {m!r} is not a positive integer')
    return m


def record_selection(r):
    """'all' or the memory basis, from the record's sector (sector.select text, sector.basis)."""
    sec = r.get('sector') or {}
    return 'all' if str(sec.get('select', '')).lower().startswith('all') else sec.get('basis')


def certified_selection(claim, res):
    """Detector selection a certificate proves, from the adapter's claim: generic 'select', 'memX'/'memZ' sector labels, Strikis
    'errorX' (a Z-memory claim) / 'errorZ' (X-memory), or the adapter's explicit select (matrix-root). None if not stated."""
    if claim.get('select') in ('all', 'X', 'Z'):
        return claim['select']
    if res.get('select') in ('all', 'X', 'Z'):
        return res['select']
    lab = str(claim.get('sector', ''))
    m = re.search(r'mem([XZ])', lab)
    if m:
        return m.group(1)
    m = re.search(r'error([XZ])', lab)
    if m:
        return {'X': 'Z', 'Z': 'X'}[m.group(1)]
    return None


def end_to_end_code(r, res):
    """Lower-bound binding for classical code records."""
    c = r['certificate']; p = []; claim = res.get('claim') or {}
    if res.get('status') != 'FULL_LOWER_BOUND_VERIFIED':
        p.append(f"adapter status {res.get('status')}")
    if res.get('distance_at_least') != c['cap'] + 1 or r['distance']['lower'] != res.get('distance_at_least'):
        p.append('record lower bound != re-derived distance_at_least = cap + 1')
    if claim.get('claim_token') != c.get('claim_token'):
        p.append('re-derived claim_token differs from the record')
    return p


def end_to_end(r, res):
    """Lower-bound binding between the record and the adapter's own result. Returns a list of problems."""
    c = r['certificate']; p = []
    claim = res.get('claim') or {}
    if res.get('status') != 'FULL_LOWER_BOUND_VERIFIED':
        p.append(f"adapter status {res.get('status')}")
    if res.get('distance_at_least') != c['cap'] + 1:
        p.append('adapter distance_at_least != certificate cap + 1')
    lvl = r['evidence']['lower_level']
    lo = r['distance']['lower']
    if lvl in ('L-cert', 'L-cert-transfer') and lo != res.get('distance_at_least'):
        p.append(f'record lower bound {lo} != re-derived distance_at_least {res.get("distance_at_least")}')
    if lvl not in ('L-cert', 'L-cert-transfer') and lo is not None and lo < res.get('distance_at_least', 0):
        p.append('record lower bound below the attached certificate')
    if claim.get('claim_token') != c.get('claim_token'):
        p.append('re-derived claim_token differs from the record')
    if r.get('kind') != 'code':   # the certified sector must be the record's sector (basis, observable mask)
        sel = certified_selection(claim, res)
        rs = record_selection(r)
        if sel is not None and sel != rs:
            p.append(f'certificate detector selection {sel} != record selection {rs}')
        cm = claim.get('observable_mask', res.get('observable_mask'))
        if cm is None:                     # memory/schedule adapters certify the full logical observable set
            cm = (1 << res['_num_observables']) - 1 if res.get('_num_observables') else None
        if cm is None or cm != res.get('_record_mask'):
            p.append(f"certified observable mask {cm} != record observable mask {res.get('_record_mask')}")
        kept = (r.get('sector') or {}).get('kept_detector_ids')
        if kept is not None and kept != res.get('_selected_detectors'):
            p.append('record sector.kept_detector_ids differs from the detectors the adapter selected')
    if r.get('kind') != 'code':
        circ = r['circuit']['sha256']
        bound = {claim.get('source_sha256'), res.get('source_sha256')} | {x.get('circuit_sha256') for x in (res.get('dem_algebra') or {}).get('circuits', [])}
        if circ not in bound:
            p.append('adapter source circuit differs from the record circuit')
    return p


def witness_algebraic(r, data_c, stim):
    """Stim-free (with the demgen backend) check of the inline full-DEM signatures."""
    import dem_algebra
    w = r.get('witness') or {}
    sig = [(tuple(sorted(s['detectors'])), sum(1 << b for b in s['observables'])) for s in w.get('signatures') or []]
    if not sig:
        return {'status': 'NOT_CHECKED', 'reason': 'record has no inline signatures'}
    full = set(dem_algebra.columns(stim.Circuit(data_c.decode())))
    acc, ob = set(), 0
    for ds, o in sig:
        acc ^= set(ds); ob ^= o
    K = record_mask(r, data_c)
    ok = len(set(sig)) == len(sig) and all(s in full for s in sig) and not acc and (ob & K) != 0 and len(sig) == r['distance']['upper']
    return {'status': 'DEM_CHECKED' if ok else 'REJECTED', 'weight': len(sig), 'backend': stim.__version__}


def witness_physical(r, data_c, tmp):
    """p=1 injection replay with real Stim (subprocess, so the demgen shim cannot stand in for Stim)."""
    w = r.get('witness') or {}
    if not w.get('signatures'):
        return {'status': 'NOT_CHECKED', 'reason': 'record has no inline signatures'}
    probe = subprocess.run([sys.executable, '-I', '-c', 'import stim; print(stim.__version__)'], capture_output=True, text=True, cwd=tmp)   # -I: no cwd/env on sys.path
    if probe.returncode or probe.stdout.startswith('demgen'):
        return {'status': 'NOT_CHECKED', 'reason': 'real Stim not installed (pip install vendor/wheels/stim-1.16.0-*.whl)'}
    circ = write_tmp(tmp, 'w.stim', data_c); wf = write_tmp(tmp, 'w.json', json.dumps(w['signatures']).encode()); out = Path(tmp) / 'w_out.json'
    K = record_mask(r, data_c)
    p = subprocess.run(py_script(ROOT / 'scripts' / 'generic_upper.py', [circ, r['circuit']['sha256'], K, wf, out]), cwd=tmp,
                       capture_output=True, text=True)
    if p.returncode:
        return {'status': 'REJECTED', 'reason': p.stderr[-300:]}
    u = json.loads(out.read_text())
    ok = u['status'] == 'UPPER_BOUND_VERIFIED' and u['weight'] == r['distance']['upper']
    return {'status': 'REPLAYED' if ok else 'REJECTED', 'weight': u['weight'], 'stim_version': u['stim_version']}


def derive_for(data, r, tmp):
    """(matrix, order, claim, producer, kernel, chunk_rel_dir, manifest) of a record's certificate, re-derived by the packaged adapter."""
    c = r['certificate']; cap = c['cap']; fam = family(r)
    if fam == 'classical':
        import cl_companion as cl
        raw = data.read(r['code']['construction']['spec']['file'])
        if sha_bytes(raw) != r['code']['construction']['spec']['sha256']:
            raise ValueError('REJECT code spec sha256 differs from the record')
        mat, order, claim, _ = cl.claim(json.loads(raw), cap)
        mrel = Data.logical(c['manifest']['file'])
        man = data.need(mrel, 'classical MANIFEST.json')
        cl_gen = Path(os.environ.get('FFDIST_CL_GEN', str(ROOT / 'classical/scripts/cl_gen')))
        cl_check = Path(os.environ.get('CL_KERNEL', os.environ.get('FFDIST_CL_CHECK', str(ROOT / 'scripts/cl_check'))))
        return mat, order, claim, cl_gen, cl_check, str(Path(mrel).parent), json.loads(man.read_text())
    data_c = data.read(r['circuit']['file'])
    if sha_bytes(data_c) != r['circuit']['sha256']:
        raise ValueError('REJECT circuit bytes differ from circuit.sha256')
    src = write_tmp(tmp, 'circuit.stim', data_c)
    v = json.loads(data.read(c['verified_json']))
    if fam == 'generic':
        import generic_algebra
        fam_dir = Path(Data.logical(c['verified_json'])).parts[2]
        sources = data.find(f'cert/schedules/{fam_dir}/SOURCES.json') or ROOT / 'production/gadgets/cert/schedules' / fam_dir / 'SOURCES.json'
        raw = sources.read_bytes()
        if sha_bytes(raw) != c['sources_sha256']:
            raise ValueError('REJECT SOURCES.json sha256 differs from the record certificate')
        sec = [x for x in json.loads(raw)['sectors'] if x['label'] == v['claim']['sector']]
        mat, order, claim, _ = generic_algebra.derive(dict(sec[0], source=str(src), sources_sha256=c['sources_sha256']), cap)
    elif fam == 'colour':
        import color_algebra
        d_, basis, A = v['sector']; mat, order, claim, _ = color_algebra.derive((int(d_), basis, tuple(A)), cap)
    elif fam == 'production':
        name = Path(chunk_dir_of(data, r)).name
        if name.startswith('ibm'):
            import ibm_algebra; mat, order, claim, _ = ibm_algebra.derive(name[3:].split('_')[0], cap)
        elif name.startswith('gross_mem'):
            import gross_algebra; mat, order, claim, _ = gross_algebra.derive(name[9], cap)
        else:
            import production_algebra; mat, order, claim, _ = production_algebra.derive(name.split('_')[0], cap)
    elif fam in SCHEDULE_FAMILIES:
        f = fam.split(':')[1]; alg = {'scaleup': 'bb_algebra', 'stage2': 'bb_algebra', 'g2bga': 'g2_algebra', 'gross318': 'gross318_algebra'}[f]
        mod = family_module(f, alg)
        mat, order, claim, _ = mod.derive(tuple(v['sector']) if f != 'gross318' else r['sector']['basis'], cap)
    elif fam == 'schedule:bb108':     # needs real Stim (see verify_lower); derive in a subprocess
        o = Path(tmp) / 'bb108_derive'; o.mkdir()
        code = ('import sys,json; sys.argv=[""]; sys.path.insert(0, %r); import verify_schedule as v; '
                '_, m, od, cl, _ = v.derive_target(%d, %d, %r, %d, %r); open(%r,"wb").write(m); open(%r,"wb").write(od); open(%r,"w").write(json.dumps(cl))'
                % (str(ROOT / 'families/bb108/schedules/scripts'), v['n'], v['candidate_id'], v['basis'], cap, str(src), str(o / 'm'), str(o / 'o'), str(o / 'c')))
        p = subprocess.run([sys.executable, '-I', '-c', code], capture_output=True, text=True, cwd=tmp)
        if p.returncode:
            raise ValueError('REJECT ' + p.stderr.strip().split('\n')[-1][:300])
        mat, order, claim = (o / 'm').read_bytes(), (o / 'o').read_bytes(), json.loads((o / 'c').read_text())
    else:
        raise NotChecked(f"no packaged regeneration route for certificate family '{fam}'")
    rel = chunk_dir_of(data, r); rel = rel[:-4] if rel.endswith('.tar') else rel
    man = data.find(rel + '/manifest.json')
    if man is None:
        raise NotChecked(f'no manifest.json for {rel} in any data root')
    prod_gen = Path(os.environ.get('FFDIST_PROD_GEN', str(REPO_ROOT / 'producers/bin/direct_stream_gen')))
    prod_check = Path(os.environ.get('FFDIST_PROD_CHECK', str(REPO_ROOT / 'producers/bin/direct_stream_check')))
    return mat, order, claim, prod_gen, prod_check, rel, json.loads(man.read_text())


def admit(data, cand, into, stim):
    """Admission of a new record: the dataset's own constructor (common.make_record, from the first data root that has
    dataset/tools/common.py) must reproduce the candidate exactly, its id must be new in every data root, and cdr's full record
    verification must return VERIFIED (and exact_verified if the record says exact). Only then is the record appended."""
    out = {'id': cand.get('id')}
    # the record constructor is the package's own pinned copy of dataset/tools/common.py
    import importlib.util
    cpath = ROOT / 'schema' / 'common.py'
    spec = importlib.util.spec_from_file_location('cd_common', cpath); common = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(common); out['constructor_sha256'] = sha_path(cpath)
    try:
        kw = {k: cand[k] for k in ('id', 'set', 'code', 'circuit', 'noise', 'sector', 'distance', 'evidence')}
        kw.update({k: cand[k] for k in ('witness', 'certificate', 'notes') if k in cand})
        again = common.make_record(**kw)
    except (ValueError, KeyError) as e:
        out.update(status='REFUSED', reason=f'record constructor refused: {e}'); return out
    if json.dumps(again, sort_keys=True) != json.dumps(cand, sort_keys=True):
        out.update(status='REFUSED', reason='candidate differs from common.make_record output'); return out
    # v7.6: ids are compared as exact decoded strings, with no Unicode normalisation; to make that unambiguous, a new id must be
    # printable ASCII without spaces (every one of the 71,872 ids in the release is), so look-alike / NFC-variant ids cannot be admitted
    if not (isinstance(cand.get('id'), str) and cand['id'] and all(32 < ord(ch) < 127 for ch in cand['id'])):
        out.update(status='REFUSED', reason='record id must be printable ASCII without spaces'); return out
    # compare decoded ids exactly, so JSON escapes cannot hide an existing id
    for f in data.record_files():
        with open(f) as fh:
            if any(line.strip() and json.loads(line).get('id') == cand['id'] for line in fh):
                out.update(status='REFUSED', reason=f'record id already exists ({f})'); return out
    target = Path(into).resolve()
    if not any(str(target).startswith(str(r) + '/') and str(target.relative_to(r)).startswith('dataset/records/') for r in data.roots):
        out.update(status='REFUSED', reason='--into must be dataset/records/SET.jsonl inside one of the --data roots'); return out
    if target.name != f"{cand['set']}.jsonl":
        out.update(status='REFUSED', reason=f"--into must be named {cand['set']}.jsonl"); return out
    v = verify_record(data, cand, stim, 1, physical=True)
    out.update({k: v.get(k) for k in ('verdict', 'lower_verdict', 'upper_verdict', 'exact_verified', 'problems', 'reason', 'lower_check', 'upper_checks')})
    if v['verdict'] != 'VERIFIED' or (cand['distance']['exact'] and not v['exact_verified']):
        out.update(status='REFUSED', reason=out.get('reason') or 'record verification did not pass: ' + str(v.get('problems'))); return out
    target.parent.mkdir(parents=True, exist_ok=True)
    with open(target, 'a') as f:
        f.write(json.dumps(cand, sort_keys=True, separators=(',', ':')) + '\n')
    out.update(status='ADMITTED', file=str(target)); return out


def spot_roots(claim_token, n, k=3):
    """SPOTCHECK_RULE.md step 2 (fixed in advance): roots chosen only by the claim token."""
    import random
    return sorted(random.Random(int(claim_token[:16], 16)).sample(range(n), min(k, n)))


def regenerate(data, r, out_root, roots='spot', threads=1, tmpdir=None):
    """Regenerate trace chunks of a record's certificate with the packaged producer into out_root/<logical chunk dir>/, compare them
    byte for byte with the manifest and check them with the packaged kernel. out_root can then be passed as an extra --data root."""
    t0 = time.monotonic(); c = r['certificate']
    out = {'id': r['id'], 'family': family(r), 'claim_token': c.get('claim_token'), 'storage': c['storage']}
    with tempfile.TemporaryDirectory(prefix='cdr_regen_', dir=tmpdir) as tmp:
        try:
            mat, order, claim, prod, kern, rel, man = derive_for(data, r, tmp)
        except NotChecked as e:
            out.update(verdict='NOT_CHECKED', reason=str(e)); return out
        except (ValueError, SystemExit) as e:
            out.update(verdict='REJECTED', reason=str(e)[:300]); return out
        except Exception as e:
            out.update(verdict='ERROR', reason=f'{type(e).__name__}: {e}'[:300]); return out
        problems = []
        if claim['claim_token'] != c.get('claim_token'):
            problems.append('re-derived claim token differs from the record')
        if man.get('claim') != claim:
            problems.append('manifest claim differs from the re-derived claim')
        out['claim'] = json.loads(json.dumps(claim))     # the re-derived claim (spot_lower compares the verified JSON with it)
        n = len(claim['roots'])
        sel = spot_roots(claim['claim_token'], n) if roots == 'spot' else list(range(n)) if roots == 'all' else [int(x) for x in roots.split(',')]
        out.update(roots_total=n, roots_selected=sel, rule='SPOTCHECK_RULE.md (sha 79825711)' if roots == 'spot' else roots)
        if problems:
            out.update(verdict='REJECTED', problems=problems, seconds=round(time.monotonic() - t0, 1)); return out
        mf = write_tmp(tmp, 'matrix.hl', mat); of = write_tmp(tmp, 'order', order)
        dest = Path(out_root) / rel; dest.mkdir(parents=True, exist_ok=True)
        (dest / Path(c['manifest']['file']).name if r.get('kind') == 'code' else dest / 'manifest.json').write_text(json.dumps(man, indent=1) + '\n')
        chunks = {ch['root_position']: ch for ch in man['chunks']}

        def one(i):
            ch = chunks[i]; f = dest / ch['file']; part = f.with_name(f.name + '.partial'); t = time.monotonic()
            p = subprocess.run([str(prod), str(mf), str(c['cap']), str(of), str(i), claim['claim_token'], str(part)], capture_output=True, text=True, timeout=7200)
            if p.returncode:
                return {'root_position': i, 'ok': False, 'reason': 'producer: ' + (p.stdout + p.stderr)[-200:]}
            os.replace(part, f); h = sha_path(f); gen_s = time.monotonic() - t
            k = subprocess.run([str(kern), str(mf), str(c['cap']), str(of), str(i), claim['claim_token'], str(f)], capture_output=True, text=True)
            kr = json.loads(k.stdout) if k.returncode == 0 else {}
            ok = h == ch['sha256'] and kr.get('status') == 'CHUNK_VERIFIED' and kr.get('nodes') == ch['nodes']
            return {'root_position': i, 'ok': ok, 'byte_identical': h == ch['sha256'], 'kernel': kr.get('status') or k.stderr[-120:],
                    'nodes': kr.get('nodes'), 'producer_seconds': round(gen_s, 1)}
        from concurrent.futures import ThreadPoolExecutor
        try:
            with ThreadPoolExecutor(max_workers=threads) as pool:
                res = list(pool.map(one, sel))
        except subprocess.TimeoutExpired:
            out.update(verdict='INCOMPLETE', reason='a chunk exceeded the 2 CPU-hour limit (SPOTCHECK_RULE.md step 5)', seconds=round(time.monotonic() - t0, 1)); return out
    out.update(chunks=res, verdict='SPOT_CHECKED' if roots == 'spot' and all(x['ok'] for x in res) else
               'REGENERATED' if all(x['ok'] for x in res) else 'REJECTED', seconds=round(time.monotonic() - t0, 1))
    return out


def spot_lower(data, r, spot):
    """Tier B (regenerate-only certificates): stand-in for verify_lower built from a regenerate() result. Requires that the
    spot check passed for this certificate (claim re-derived by the packaged adapter == record token == manifest claim; the
    selected chunks regenerated byte-identically and accepted by the kernel). The lower-bound binding checks of end_to_end then
    run on the certificate's verified JSON, whose claim must equal the re-derived claim token. Every other chunk is unchecked."""
    c = r['certificate']
    if spot.get('verdict') != 'SPOT_CHECKED' or spot.get('claim_token') != c.get('claim_token'):
        raise NotChecked(f"no passing spot check for claim {str(c.get('claim_token'))[:12]}")
    v = json.loads(data.read(c['verified_json']))
    if sha_bytes(data.read(c['verified_json'])) != c['sha256'] or (v.get('claim') or {}).get('claim_token') != c['claim_token']:
        raise ValueError('REJECT verified JSON does not match the record certificate')
    if spot.get('claim') is None:
        raise NotChecked('spot-check result carries no re-derived claim (re-run ffdist_frontdoor.py regenerate)')
    if json.loads(json.dumps(v.get('claim'))) != spot['claim']:
        raise ValueError('REJECT verified JSON claim differs from the claim re-derived by the spot check')
    res = dict(v, status=v.get('status')); res.pop('root_checks', None)
    if r.get('kind') == 'code':
        return res, None
    data_c = data.read(r['circuit']['file'])
    if sha_bytes(data_c) != r['circuit']['sha256']:
        raise ValueError('REJECT circuit bytes differ from circuit.sha256')
    return res, data_c


def selected_detectors(r, data_c):
    """Detector ids the generic selection rule keeps for the record's selection (for records stating kept_detector_ids)."""
    import generic_algebra
    kinds, _ = generic_algebra.scan(_STIM.Circuit(data_c.decode()))
    sel = record_selection(r)
    return list(range(len(kinds))) if sel == 'all' else [i for i, k in enumerate(kinds) if k == sel]


def verify_record(data, r, stim, threads=1, physical=True, tmpdir=None, lower_only=False, spot=None):
    """Verdict of one record. lower_verdict / upper_verdict are reported separately; the record verdict is
    VERIFIED   only if the record is consistent, its lower bound is VERIFIED and every stated upper-bound check passed;
    PARTIAL    lower bound VERIFIED, but an upper-bound check could not run here (e.g. no real Stim for the replay);
    REJECTED   any inconsistency or failed check;  NOT_CHECKED / ERROR / NO_CERTIFICATE as described in the module docstring."""
    t0 = time.monotonic()
    out = {'id': r['id'], 'family': family(r), 'lower': (r.get('distance') or {}).get('lower'), 'upper': (r.get('distance') or {}).get('upper'),
           'lower_level': (r.get('evidence') or {}).get('lower_level'), 'upper_level': (r.get('evidence') or {}).get('upper_level')}
    schema = check_schema(r)
    if schema:
        out.update(verdict='REJECTED', lower_verdict='NOT_RUN', upper_verdict='NOT_RUN', problems=schema, exact_verified=False)
        return out
    if not r.get('certificate') or r['evidence']['lower_level'] not in ('L-cert', 'L-cert-transfer'):
        out.update(verdict='NO_CERTIFICATE', reason=f"lower level {r['evidence']['lower_level']} has no proof object", exact_verified=False)
        return out

    def stop(verdict, reason):
        out.update(verdict=verdict, lower_verdict=verdict, reason=reason, exact_verified=False, seconds=round(time.monotonic() - t0, 2))
        return out
    with tempfile.TemporaryDirectory(prefix='cdr_', dir=tmpdir) as tmp:
        try:
            res, data_c = verify_lower(data, r, tmp, threads) if spot is None else spot_lower(data, r, spot)
            if data_c is not None:
                res['_record_mask'] = record_mask(r, data_c); res['_num_observables'] = num_observables(data_c)
                if (r.get('sector') or {}).get('kept_detector_ids') is not None:
                    res['_selected_detectors'] = selected_detectors(r, data_c)
        except NotChecked as e:
            return stop('NOT_CHECKED', str(e))
        except OSError as e:
            return stop('NOT_CHECKED', f'missing file: {e}')
        except (ValueError, SystemExit) as e:
            return stop('REJECTED', str(e)[:400])
        except Exception as e:   # an adapter crash is neither a pass nor a proven rejection
            return stop('ERROR', f'{type(e).__name__}: {e}'[:400])
        prob = end_to_end(r, res) if r.get('kind') != 'code' else end_to_end_code(r, res)
        out['lower_check'] = {k: res.get(k) for k in ('status', 'distance_at_least', 'nodes', 'compressed_bytes', 'checker_sha256',
                                                      'adapter_sha256', 'companion_sha256', 'dem_backend')}
        out['lower_check']['claim_token'] = (res.get('claim') or {}).get('claim_token')
        out['_claim'] = json.loads(json.dumps(res.get('claim'))) if res.get('claim') else None   # re-derived claim (internal; transfers)
        out['lower_verdict'] = 'REJECTED' if prob else 'VERIFIED'
        out['_spot'] = bool(res.get('_spot'))
        up = r['distance']['upper']; up_lvl = r['evidence']['upper_level']; checks = []
        if lower_only:
            out['upper_verdict'] = 'NOT_RUN'
        elif up is None:
            out['upper_verdict'] = 'NONE'          # the record states no upper bound (check_schema: no witness, level none)
        elif r.get('kind') == 'code':
            wpath = data.find(r['witness']['file']) if r['witness'].get('file') else None
            if wpath is None:
                checks.append({'check': 'codeword', 'status': 'NOT_CHECKED', 'reason': 'witness file not in any data root'})
            else:
                import cl_companion as cl
                try:
                    w = cl.witness(json.loads(data.read(r['code']['construction']['spec']['file'])), str(wpath))
                    ok = w['status'] == 'UPPER_WITNESS_VERIFIED' and w['distance_at_most'] == up
                    checks.append({'check': 'codeword', 'status': 'VERIFIED' if ok else 'REJECTED', 'weight': w['distance_at_most']})
                except (ValueError, SystemExit) as e:
                    checks.append({'check': 'codeword', 'status': 'REJECTED', 'reason': str(e)[:200]})
        else:
            a_ = witness_algebraic(r, data_c, stim); a_['check'] = 'dem-signatures'; checks.append(a_)
            if up_lvl == 'replayed':
                if physical:
                    ph = witness_physical(r, data_c, tmp)
                else:
                    ph = {'status': 'NOT_CHECKED', 'reason': 'physical replay skipped (--no-replay)'}
                ph['check'] = 'p1-replay'; checks.append(ph)
        if checks:
            out['upper_checks'] = checks
            st = [x['status'] for x in checks]
            out['upper_verdict'] = 'REJECTED' if 'REJECTED' in st else 'NOT_CHECKED' if 'NOT_CHECKED' in st else 'VERIFIED'
    out['problems'] = prob + [f"upper check {x['check']}: {x.get('reason', 'rejected')}" for x in out.get('upper_checks', []) if x['status'] == 'REJECTED']
    lv, uv = out['lower_verdict'], out['upper_verdict']
    if (spot is not None or out.get('_spot')) and lv == 'VERIFIED':
        out['lower_verdict'] = lv = 'SPOT_CHECKED'                  # tier B: the lower bound is NOT re-verified in full
    out['verdict'] = ('REJECTED' if out['problems'] or 'REJECTED' in (lv, uv) else
                      'SPOT_CHECKED' if lv == 'SPOT_CHECKED' and uv in ('VERIFIED', 'NONE') else
                      'VERIFIED' if lv == 'VERIFIED' and uv in ('VERIFIED', 'NONE') else
                      'PARTIAL' if lv == 'VERIFIED' else 'NOT_CHECKED')
    d = r['distance']
    out['exact_verified'] = (out['verdict'] == 'VERIFIED' and d['exact'] and uv == 'VERIFIED' and d['lower'] == d['upper']
                             == res.get('distance_at_least') and all(x.get('weight') == d['upper'] for x in out.get('upper_checks', [])))
    out['seconds'] = round(time.monotonic() - t0, 2)
    return out


_CTX = None
_RCTX = None


def _regen_job(r):
    data, into, roots = _RCTX
    return regenerate(data, r, into, roots)




def _set_job(r):
    data, stim, threads, physical = _CTX
    return safe_verify_record(data, r, stim, threads, physical)


def safe_verify_record(data, r, stim, threads=1, physical=True, **kw):
    """verify_record with a fail-closed boundary: any exception (malformed record, witness processing) is an ERROR verdict."""
    try:
        return verify_record(data, r, stim, threads, physical, **kw)
    except Exception as e:
        return {'id': r.get('id') if isinstance(r, dict) else None, 'verdict': 'ERROR', 'lower_verdict': None, 'upper_verdict': None,
                'exact_verified': False, 'reason': f'{type(e).__name__}: {e}'[:400]}


QUERY_FIELDS = ('id', 'set', 'family', 'code', 'n', 'k', 'experiment', 'basis', 'lower', 'upper', 'exact', 'lower_level', 'upper_level', 'storage', 'cap')


def row(r):
    c = r.get('certificate') or {}
    return {'id': r['id'], 'set': r['set'], 'family': r['code'].get('family'), 'code': r['code'].get('name'), 'n': r['code'].get('n'),
            'k': r['code'].get('k'), 'experiment': (r.get('circuit') or {}).get('experiment', 'classical code'),
            'basis': (r.get('sector') or {}).get('basis'), 'lower': r['distance']['lower'], 'upper': r['distance']['upper'],
            'exact': r['distance']['exact'], 'lower_level': r['evidence']['lower_level'], 'upper_level': r['evidence']['upper_level'],
            'storage': c.get('storage'), 'cap': c.get('cap')}


def cmd_query(a, data):
    n = 0
    for r in data.records(a.set):
        x = row(r)
        if a.level and x['lower_level'] not in a.level.split(','):
            continue
        if a.exact and not x['exact']:
            continue
        if a.certified and x['lower_level'] not in ('L-cert', 'L-cert-transfer'):
            continue
        if a.family and a.family.lower() not in str(x['family']).lower():
            continue
        if a.code and a.code.lower() not in str(x['code']).lower():
            continue
        if a.min_distance and (x['lower'] or 0) < a.min_distance:
            continue
        if n == 0 and a.format == 'tsv':
            print('\t'.join(QUERY_FIELDS))
        print(x['id'] if a.format == 'ids' else json.dumps(x) if a.format == 'json' else '\t'.join(str(x[k]) for k in QUERY_FIELDS))
        n += 1
        if a.limit and n >= a.limit:
            break
    print(f'# {n} records', file=sys.stderr)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--data', action='append', default=None, help='data root (repeatable); default: $CD_DATA')
    p.add_argument('--backend', choices=['demgen', 'stim'], default='demgen')
    p.add_argument('--strict-containment', action='store_true', help='refuse files that resolve (through symlinks) outside the data roots and the package')
    sub = p.add_subparsers(dest='cmd', required=True)
    q = sub.add_parser('query'); q.add_argument('--set', type=lambda s: s.split(',')); q.add_argument('--level'); q.add_argument('--family')
    q.add_argument('--code'); q.add_argument('--exact', action='store_true'); q.add_argument('--certified', action='store_true')
    q.add_argument('--min-distance', type=int); q.add_argument('--limit', type=int); q.add_argument('--format', choices=['tsv', 'json', 'ids'], default='tsv')
    v = sub.add_parser('verify-record'); v.add_argument('id'); v.add_argument('--threads', type=int, default=1); v.add_argument('--out')
    v.add_argument('--no-replay', action='store_true', help='skip the real-Stim physical witness replay')
    v.add_argument('--spot', help='tier B: a regenerate() result for this record\'s certificate (lower bound spot-checked only)')
    g = sub.add_parser('regenerate', help='regenerate trace chunks with the packaged producer (spot check or all)')
    g.add_argument('id'); g.add_argument('--roots', default='spot', help="'spot' (SPOTCHECK_RULE.md), 'all', or a comma list")
    g.add_argument('--into', required=True, help='output data root; afterwards pass it as an extra --data'); g.add_argument('--threads', type=int, default=1)
    g.add_argument('--out')
    ad = sub.add_parser('admit', help='re-verify a candidate record (producer/new_circuit.py record) and append it to a records file')
    ad.add_argument('candidate'); ad.add_argument('--into', required=True, help='records/SET.jsonl inside a data root'); ad.add_argument('--out')
    gs = sub.add_parser('regen-set', help='spot-check every regenerate-only certificate (one record per claim token) of the given sets')
    gs.add_argument('--sets', required=True); gs.add_argument('--into', required=True); gs.add_argument('--workers', type=int, default=1)
    gs.add_argument('--roots', default='spot'); gs.add_argument('--out', required=True)
    vs = sub.add_parser('verify-spot-set', help='tier B: verify regenerate-only records against regen-set spot-check results')
    vs.add_argument('--sets', required=True); vs.add_argument('--spots', required=True, action='append'); vs.add_argument('--out', required=True)
    s = sub.add_parser('verify-set'); s.add_argument('--set', required=True); s.add_argument('--limit', type=int); s.add_argument('--ids')
    s.add_argument('--certified-only', action='store_true', help='skip (and list as SKIPPED_NO_CERTIFICATE) records without a proof object')
    s.add_argument('--allow-partial', action='store_true', help='exit 0 unless a record is REJECTED / ERROR / NOT_FOUND (stated in the summary)')
    s.add_argument('--threads', type=int, default=1); s.add_argument('--workers', type=int, default=1); s.add_argument('--no-replay', action='store_true'); s.add_argument('--out', required=True)
    a = p.parse_args()
    roots = a.data or [x for x in os.environ.get('CD_DATA', '').split(':') if x]
    data = Data(roots)
    os.environ['CD_DATA'] = ':'.join(str(r) for r in data.roots)   # scripts/locate.py (family adapters) reads the same roots
    if a.strict_containment:
        os.environ['CD_STRICT_CONTAINMENT'] = '1'
    if a.cmd == 'query':
        return cmd_query(a, data)
    stim = backend(a.backend)
    sys.path.insert(2, str(ROOT / 'scripts'))
    if a.cmd == 'verify-record':
        try:
            rec_ = data.record(a.id)
        except SystemExit:
            out = {'id': a.id, 'verdict': 'NOT_FOUND', 'lower_verdict': None, 'upper_verdict': None, 'exact_verified': False,
                   'reason': 'record id not in any data root'}
            if a.out:
                Path(a.out).write_text(json.dumps(out, indent=1) + '\n')
            print(json.dumps(out)); sys.exit(2)
        out = safe_verify_record(data, rec_, stim, a.threads, not a.no_replay, spot=json.loads(Path(a.spot).read_text()) if a.spot else None)
        if a.out:
            Path(a.out).write_text(json.dumps(out, indent=1) + '\n')
        print(json.dumps(out))
        sys.exit(0 if out['verdict'] == 'VERIFIED' else 1)
    if a.cmd == 'regenerate':
        out = regenerate(data, data.record(a.id), a.into, a.roots, a.threads)
        if a.out:
            Path(a.out).write_text(json.dumps(out, indent=1) + '\n')
        print(json.dumps(out))
        sys.exit(0 if out['verdict'] in ('SPOT_CHECKED', 'REGENERATED') else 1)
    if a.cmd == 'admit':
        cand = json.loads(Path(a.candidate).read_text()); res = admit(data, cand, a.into, stim)
        if a.out:
            Path(a.out).write_text(json.dumps(res, indent=1) + '\n')
        print(json.dumps({k: res.get(k) for k in ('status', 'id', 'reason', 'verdict', 'lower_verdict', 'upper_verdict', 'exact_verified')}))
        sys.exit(0 if res['status'] == 'ADMITTED' else 1)
    if a.cmd == 'verify-spot-set':
        for f in a.spots:
            for x in json.loads(Path(f).read_text())['results']:
                if x.get('verdict') == 'SPOT_CHECKED':
                    SPOTS[x['claim_token']] = x
        res = []
        for r in data.records(a.sets.split(',')):
            c = r.get('certificate') or {}
            if r['evidence']['lower_level'] not in ('L-cert', 'L-cert-transfer') or not c:
                continue
            if c.get('storage') in ('regenerate', 'dockerdata'):
                x = safe_verify_record(data, r, stim, 1, True, spot=SPOTS.get(c.get('claim_token'), {'verdict': 'MISSING'}))
            elif c.get('storage') == 'transfer':
                x = safe_verify_record(data, r, stim, 1, True)
            else:
                continue
            res.append(x); print(json.dumps({k: x.get(k) for k in ('id', 'verdict', 'lower_verdict', 'upper_verdict', 'reason')}), flush=True)
        summ = {'sets': a.sets, 'records': len(res), 'verdicts': {}}
        for x in res:
            summ['verdicts'][x['verdict']] = summ['verdicts'].get(x['verdict'], 0) + 1
        Path(a.out).write_text(json.dumps({'summary': summ, 'results': res}, indent=1) + '\n'); print(json.dumps(summ))
        sys.exit(0 if res and all(x['verdict'] in ('SPOT_CHECKED', 'VERIFIED') for x in res) else 1)
    if a.cmd == 'regen-set':
        todo, seen = [], set()
        for r in data.records(a.sets.split(',')):
            c = r.get('certificate') or {}
            if r['evidence']['lower_level'] == 'L-cert' and c.get('storage') in ('regenerate', 'dockerdata') and c.get('claim_token') not in seen:
                seen.add(c.get('claim_token')); todo.append(r)
        global _RCTX
        _RCTX = (data, a.into, a.roots)
        res = []; t0 = time.monotonic()
        with multiprocessing.get_context('fork').Pool(a.workers) as pool:
            for x in pool.imap_unordered(_regen_job, todo):
                res.append(x); print(json.dumps({k: x.get(k) for k in ('id', 'verdict', 'lower_verdict', 'upper_verdict', 'exact_verified', 'reason', 'seconds')}), flush=True)
        summ = {'sets': a.sets, 'certificates': len(res), 'seconds': round(time.monotonic() - t0, 1), 'verdicts': {}}
        for x in res:
            summ['verdicts'][x['verdict']] = summ['verdicts'].get(x['verdict'], 0) + 1
        Path(a.out).write_text(json.dumps({'summary': summ, 'results': res}, indent=1) + '\n'); print(json.dumps(summ))
        sys.exit(0 if res and all(x['verdict'] in ('SPOT_CHECKED', 'REGENERATED') for x in res) else 1)
    if a.cmd == 'verify-set':
        # Exit contract: 0 only if every selected record was attempted and is VERIFIED (and no requested id is missing);
        # 1 if any record is not VERIFIED; 2 if requested ids were not found. Counts say what was selected, attempted and omitted.
        ids = [x for x in Path(a.ids).read_text().split()] if a.ids else None
        recs = list(data.records([a.set]))
        missing = sorted(set(ids) - {r['id'] for r in recs}) if ids is not None else []
        sel = [r for r in recs if ids is None or r['id'] in set(ids)]
        skipped = [r['id'] for r in sel if a.certified_only and not r.get('certificate')]
        todo = [r for r in sel if not (a.certified_only and not r.get('certificate'))][:a.limit or None]
        t0 = time.monotonic(); res = []
        global _CTX
        _CTX = (data, stim, a.threads, not a.no_replay)
        with multiprocessing.get_context('fork').Pool(a.workers) as pool:   # each worker checks whole records, single-threaded
            for x in pool.imap(_set_job, todo):
                res.append(x)
                print(json.dumps({k: x.get(k) for k in ('id', 'verdict', 'lower_verdict', 'upper_verdict', 'exact_verified', 'reason', 'seconds')}), flush=True)
        summ = {'set': a.set, 'selected': len(sel), 'attempted': len(res), 'skipped_no_certificate': len(skipped),
                'not_attempted_limit': len(sel) - len(skipped) - len(res), 'requested_ids_not_found': missing,
                'seconds': round(time.monotonic() - t0, 1), 'verdicts': {}}
        for x in res:
            for key, val in (('verdicts', x['verdict']), ('lower_verdicts', x.get('lower_verdict')), ('upper_verdicts', x.get('upper_verdict')),
                             ('exact_verified', x.get('exact_verified'))):
                summ.setdefault(key, {}); summ[key][str(val)] = summ[key].get(str(val), 0) + 1
        # every selected / requested id appears in the results with a status
        res += [{'id': i, 'verdict': 'SKIPPED_NO_CERTIFICATE', 'lower_verdict': None, 'upper_verdict': None, 'exact_verified': False,
                 'reason': '--certified-only'} for i in skipped]
        done = {x['id'] for x in res}
        res += [{'id': r['id'], 'verdict': 'NOT_ATTEMPTED', 'lower_verdict': None, 'upper_verdict': None, 'exact_verified': False,
                 'reason': '--limit'} for r in sel if r['id'] not in done]
        res += [{'id': i, 'verdict': 'NOT_FOUND', 'lower_verdict': None, 'upper_verdict': None, 'exact_verified': False,
                 'reason': 'requested id not in any data root'} for i in missing]
        summ['verdicts'] = {}
        for x in res:
            summ['verdicts'][x['verdict']] = summ['verdicts'].get(x['verdict'], 0) + 1
        summ['all_verified'] = bool(res) and all(x['verdict'] == 'VERIFIED' for x in res)
        summ['exit_policy'] = ('--allow-partial: exit 0 unless a record is REJECTED / ERROR / NOT_FOUND' if a.allow_partial else
                               'strict: exit 0 only if every selected and requested record is VERIFIED')
        bad = {'REJECTED', 'ERROR', 'NOT_FOUND'}
        code = (0 if summ['all_verified'] else 1) if not a.allow_partial else (1 if any(x['verdict'] in bad for x in res) else 0)
        summ['exit_status'] = 2 if missing else code
        Path(a.out).write_text(json.dumps({'summary': summ, 'results': res}, indent=1) + '\n')
        print(json.dumps(summ))
        sys.exit(summ['exit_status'])

if __name__ == '__main__':
    main()
