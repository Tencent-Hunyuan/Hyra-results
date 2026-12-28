#!/usr/bin/env python3
"""UNTRUSTED driver of the two-gross streamed rerun (one sector per config). Nothing it says is believed: the combiner
twogross_combine.py re-derives coverage from the result lines, and every line carries the argv, the exit codes, the checker's
own JSON verdict and the shas of every binary and input.

  twogross_run.py CONFIG freeze      sha every binary, script and input into OUTDIR/FREEZE.json (refuses to overwrite)
  twogross_run.py CONFIG run CORES   re-verify FREEZE, run the plan, count the tasks, then every unit not yet final;
                               appends to OUTDIR/RESULTS.jsonl; INFRA units are left for `rerun`
  twogross_run.py CONFIG rerun UNIT CAUSE.json CORES   one rerun of an INFRA unit (failure policy rule 3): CAUSE.json must
                               carry a UTC timestamp earlier than now and name the unit; at most one rerun per unit
  CORES: a list of core pairs, e.g. 80,81:82,83 (one unit per pair; not frozen, recorded on every line).

Units: L1 = (root, task j) with the producer pl_level1 streaming task j into ffdist pl-fast --l1s, which reads the root's
frozen prepass file (config "prepass": one file per root, made once by `pl_level1` with E1_COUNT + E1_PREPASS, sha in FREEZE);
L2 = a range of image pairs, pl_level2 into ffdist pl-fast --l2s. Producer and checker of a unit share one core pair.
No trace touches the disk: the only files are this directory's logs (producer per-task node counts, checker stderr).
Statuses: VERIFIED (checker exit 0 and its JSON says *_VERIFIED), REJECTED (checker exit 2), INFRA (anything else)."""
import datetime, hashlib, json, os, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()


def utc():
    return datetime.datetime.now(datetime.timezone.utc).strftime('%Y-%m-%dT%H:%M:%S.%fZ')


class Run:
    def __init__(self, cfgp, cores=None):
        self.cfgp = Path(cfgp); self.cfg = json.loads(self.cfgp.read_text())
        self.cores = [list(map(int, p.split(','))) for p in cores.split(':')] if cores else None
        self.out = Path(self.cfg['outdir']); self.logs = self.out / 'logs'
        self.res = self.out / 'RESULTS.jsonl'; self.lock = threading.Lock()

    # ---------------------------------------------------------------- freeze
    def files(self):
        c = self.cfg
        f = {'checker': c['checker'], 'producer_l1': c['producer_l1'], 'producer_l2': c['producer_l2'],
             'driver': __file__, 'combiner': str(Path(__file__).with_name('twogross_combine.py')), 'config': str(self.cfgp)}
        for k, v in c['common'].items(): f['common.' + k] = v
        for k, v in c['full'].items(): f['full.' + k] = v
        for k, v in c['l1_inputs'].items(): f['l1.' + k] = v
        for k, v in c['l2_inputs'].items(): f['l2.' + k] = v
        for i, v in enumerate(c['prepass']): f[f'prepass.{i}'] = v
        return f

    def freeze(self):
        self.out.mkdir(parents=True, exist_ok=True)
        fz = self.out / 'FREEZE.json'
        if fz.exists(): sys.exit('FREEZE.json exists: refusing to overwrite')
        fz.write_text(json.dumps({'utc': utc(), 'sector': self.cfg['sector'], 'W': self.cfg['W'],
                                  'sha256': {k: sha(v) for k, v in self.files().items()},
                                  'paths': self.files()}, indent=1) + '\n')
        print('frozen', fz)

    def verify_freeze(self):
        fz = json.loads((self.out / 'FREEZE.json').read_text())
        now = {k: sha(v) for k, v in self.files().items()}
        bad = [k for k in fz['sha256'] if fz['sha256'][k] != now.get(k)] + [k for k in now if k not in fz['sha256']]
        if bad: sys.exit(f'FREEZE mismatch: {bad}')
        self.shas = now; self.freeze_utc = fz['utc']

    # ---------------------------------------------------------------- commands
    def common_args(self):
        c = self.cfg['common']
        return [c['R'], c['E'], c['order'], c['witness'], c['cmap'], c['span'], c['list'], str(self.cfg['W'])]

    def l1_cmds(self, root, a, b):
        c = self.cfg; l1 = c['l1_inputs']
        prod = [c['producer_l1'], l1['ecode'], l1['perms'], str(c['W']), '1', str(self.logs / f'L1_r{root}_t{a}.skel')]
        env = dict(c['l1_env'], E1_STREAM='1', E1_ROOT=str(root), E1_FROM=str(a), E1_TO=str(b))
        chk = [c['checker'], '--l1s'] + self.common_args() + [str(root), c['prepass'][root], str(a), str(b)]
        return prod, env, chk

    def l2_cmds(self, a, b):
        c = self.cfg; l2 = c['l2_inputs']
        prod = [c['producer_l2'], l2['dem'], l2['cmap'], l2['ecode'], l2['images'], str(c['W']), '1']
        env = {'E2_STREAM': '1', 'E2_FROM': str(a), 'E2_TO': str(b)}
        chk = [c['checker'], '--l2s'] + self.common_args() + [str(a), str(b)]
        return prod, env, chk

    def record(self, rec):
        rec.update({'freeze_utc': self.freeze_utc, 'sha256': self.shas})
        with self.lock, open(self.res, 'a') as f:
            f.write(json.dumps(rec, sort_keys=True) + '\n'); f.flush(); os.fsync(f.fileno())

    def pipe(self, uid, kind, prod, env, chk, cores, attempt):
        """producer | checker on one core pair; returns the result record."""
        cs = ','.join(map(str, cores)); t0 = time.time(); start = utc()
        pe = open(self.logs / f'{uid}.a{attempt}.prod.err', 'wb'); ce = open(self.logs / f'{uid}.a{attempt}.chk.err', 'wb')
        penv = dict(os.environ, **env)
        p = subprocess.Popen(['taskset', '-c', cs] + prod, stdout=subprocess.PIPE, stderr=pe, env=penv)
        q = subprocess.Popen(['taskset', '-c', cs] + chk, stdin=p.stdout, stdout=subprocess.PIPE, stderr=ce)
        p.stdout.close()
        try:
            out, _ = q.communicate(timeout=self.cfg['timeout_s']); timed_out = False
        except subprocess.TimeoutExpired:
            q.kill(); p.kill(); out, _ = q.communicate(); timed_out = True
        try:
            prc = p.wait(timeout=60)
        except subprocess.TimeoutExpired:
            p.kill(); prc = p.wait()
        pe.close(); ce.close()
        txt = out.decode(errors='replace').strip()
        try:
            verdict = json.loads(txt.splitlines()[-1]) if txt else None
        except ValueError:
            verdict = None
        st = verdict.get('status') if isinstance(verdict, dict) else None
        if q.returncode == 0 and st in ('L1_VERIFIED', 'L2_VERIFIED') and prc == 0 and not timed_out:
            status = 'VERIFIED'
        elif q.returncode == 2 and st == 'REJECTED':
            status = 'REJECTED'
        else:
            status = 'INFRA'
        return {'unit': uid, 'kind': kind, 'attempt': attempt, 'status': status, 'checker_json': verdict,
                'checker_stdout': txt[:2000], 'rc_checker': q.returncode, 'rc_producer': prc, 'timed_out': timed_out,
                'argv_producer': prod, 'env_producer': env, 'argv_checker': chk, 'cores': cores,
                'start_utc': start, 'end_utc': utc(), 'seconds': round(time.time() - t0, 3)}

    # ---------------------------------------------------------------- run
    def done_units(self):
        final = {}
        if self.res.exists():
            for ln in self.res.read_text().splitlines():
                r = json.loads(ln); final.setdefault(r['unit'], []).append(r)
        return final

    def run(self):
        self.verify_freeze(); self.logs.mkdir(parents=True, exist_ok=True)
        seen = self.done_units(); c = self.cfg
        if 'plan' not in seen:
            chk = [c['checker'], '--plan'] + self.common_args() + ['--full', c['full']['F'], c['full']['transfer']]
            t0 = time.time(); start = utc(); p = subprocess.run(['taskset', '-c', ','.join(map(str, self.cores[0]))] + chk,
                                                               capture_output=True)
            txt = p.stdout.decode(errors='replace').strip()
            try: v = json.loads(txt.splitlines()[-1])
            except (ValueError, IndexError): v = None
            ok = p.returncode == 0 and isinstance(v, dict) and v.get('status') == 'PLAN_VERIFIED'
            self.record({'unit': 'plan', 'kind': 'plan', 'attempt': 1, 'status': 'VERIFIED' if ok else
                         ('REJECTED' if p.returncode == 2 else 'INFRA'), 'checker_json': v, 'checker_stdout': txt[:2000],
                         'rc_checker': p.returncode, 'argv_checker': chk, 'start_utc': start, 'end_utc': utc(),
                         'seconds': round(time.time() - t0, 3), 'stderr_tail': p.stderr.decode(errors='replace')[-2000:]})
            if not ok: sys.exit('plan not verified: stop (failure policy rule 1)')
        cnt = self.out / 'counts.json'
        if not cnt.exists():
            l1 = c['l1_inputs']
            p = subprocess.run(['taskset', '-c', ','.join(map(str, self.cores[0])), c['producer_l1'], l1['ecode'], l1['perms'],
                                str(c['W']), '1', str(self.logs / 'count.skel')], capture_output=True,
                               env=dict(os.environ, **c['l1_env'], E1_COUNT='1'))
            if p.returncode != 0: sys.exit('task count failed')
            cnt.write_text(p.stdout.decode())
        counts = json.loads(cnt.read_text())['tasks']   # producer counts (untrusted; the combiner uses the checker's cuts)
        if len(counts) != len(c['prepass']): sys.exit('root count differs from the frozen prepass files')
        npairs = sum(1 for _ in open(c['l2_inputs']['images']))
        units = [('L1', f'L1_r{r}_t{j}', (r, j, j + 1)) for r in range(len(counts)) for j in range(counts[r])]
        step = c['l2_pairs_per_unit']
        units += [('L2', f'L2_{a}', (a, min(a + step, npairs))) for a in range(0, npairs, step)]
        todo = [u for u in units if u[1] not in seen]
        print(f'{len(units)} units, {len(todo)} to run', flush=True)
        free = list(map(tuple, self.cores)); flock = threading.Lock()

        def work(u):
            with flock: cores = free.pop()
            try:
                kind, uid, args = u
                prod, env, chk = self.l1_cmds(*args) if kind == 'L1' else self.l2_cmds(*args)
                rec = self.pipe(uid, kind, prod, env, chk, list(cores), 1)
                self.record(rec)
                if rec['status'] != 'VERIFIED': print(f"{uid} {rec['status']}", flush=True)
            finally:
                with flock: free.append(cores)
        with ThreadPoolExecutor(max_workers=len(free)) as ex:
            list(ex.map(work, todo))
        print('run finished', utc(), flush=True)

    def rerun(self, uid, causep):
        self.verify_freeze(); self.logs.mkdir(parents=True, exist_ok=True)
        cause = json.loads(Path(causep).read_text()); seen = self.done_units().get(uid, [])
        if not seen or seen[-1]['status'] != 'INFRA': sys.exit('only an INFRA unit may be rerun')
        if len(seen) > 1: sys.exit('at most one rerun per unit')
        if cause.get('unit') != uid or not cause.get('cause') or cause.get('utc', '9') >= utc(): sys.exit('cause file invalid')
        r0 = seen[0]
        prod, env, chk = r0['argv_producer'], r0['env_producer'], r0['argv_checker']
        rec = self.pipe(uid, r0['kind'], prod, env, chk, self.cores[0], 2)
        rec['cause_file'] = str(causep); rec['cause_sha256'] = sha(causep); rec['cause_utc'] = cause['utc']
        self.record(rec); print(uid, rec['status'])


if __name__ == '__main__':
    cmd = sys.argv[2]
    R = Run(sys.argv[1], {'freeze': None, 'run': sys.argv[3] if cmd == 'run' else None,
                          'rerun': sys.argv[5] if cmd == 'rerun' else None}[cmd])
    {'freeze': lambda: R.freeze(), 'run': lambda: R.run(),
     'rerun': lambda: R.rerun(sys.argv[3], sys.argv[4])}[cmd]()
