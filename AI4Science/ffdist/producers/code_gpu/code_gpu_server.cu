// g1serve5 = g1serve4 + periodic malloc_trim (G1_MALLOC_TRIM_SEC, default 30; 0 = off = g1serve4) + G1_TRIM_THRESHOLD_MB (default 1024 = g1serve4).
// g1serve4 = g1serve3 + G1_QMAXMB launch backpressure (default 0 = off = g1serve3 behaviour).
// Streaming GPU producer feeding N checker processes with TL1S streams (UNTRUSTED producer; the checker decides).
// Same node rule and record bytes as the CPU producer.
//
// Output (G1_TL1S=1, default): per unit, the tasks in order, each 'TL1S' + the TL1B header fields + its records, with
// NO length prefix; bytes are written AS SOON AS THEY ARE IN ORDER, so no task frame is ever held whole:
// - a task is an item tree (an item = a DFS subtree; a suspended item = its prefix bytes, then its sub-items in
// order). Each task has a cursor; when the next item in stream order has its bytes, they are queued to the unit's
// writer thread at once (moved, not copied) and the cursor advances; out-of-order bytes wait in their item.
// - the unit's current task streams; later tasks of the unit may run ahead, but their buffered bytes count against
// the unit cap (G1_AHEADMB): above it, only the current task's items are launched.
// G1_TL1S=0 writes the old TL1B frames (u64 length + frame) for regression against the frozen producer.
// Host side (the measured bottleneck: page faults, pageable copies, spin waits): two launch slots (double-buffered
// rounds), pinned host arenas, blocking sync, large-allocation malloc tuning (no mmap/munmap churn).
//
// usage: as g1serve (code.txt perms.txt W split units.txt logdir 'checker template'; G1_TASK_TEMPLATE; G1_SLOTS,
// G1_PREFETCH, G1_AHEAD, G1_AHEADMB, G1_PREPASS, G1_GPU, G1_BUDGET, G1_ARENA, ...) + G1_TL1S, G1_NSLOT, G1_BLOCKSYNC.
#define G1_NO_MAIN
#include "code_gpu_worker.cu"
#include <thread>
#include <mutex>
#include <condition_variable>
#include <deque>
#include <map>
#include <unordered_map>
#include <atomic>
#include <csignal>
#include <unistd.h>
#include <malloc.h>

struct Rec {
    Item it; long long parent = -1, root = -1; int unit = -1; long long task = -1;   // task = position in the unit's seq (roots only)
    int state = 0;            // 0 pending / in flight, 1 done (bytes = all its bytes), 2 suspended (bytes = prefix, subs)
    bool written = false; vector<uint8_t> bytes; vector<long long> subs; size_t next_sub = 0; long long nodes = 0;
    vector<uint16_t> key;     // stream-order key within the task: the sub-item index path from the root
};
struct Unit {
    int r; long long A, B, next_enq = 0, cur = 0;   // seq positions: tasks [0, next_enq) enqueued, cur = streaming task
    bool range = false; int ra = 0, rb = 0; vector<pair<int, long long>> seq;
    vector<long long> troot;                        // seq position -> root rec id (-1 not yet enqueued / finished)
    vector<vector<long long>> tstk;                 // per task: stack of suspended recs being written
    vector<long long> tcur;                         // per task: next rec to write (-1: start at the root)
    long long buffered = 0;                         // bytes held in recs of this unit, not yet queued
    // writer queue
    std::mutex mu; std::condition_variable cv; std::deque<vector<uint8_t>> q; long long qbytes = 0; bool all_queued = false;
    std::atomic<bool> finished{false}; int rc = -1; long long nodes = 0, bytes = 0; double sec = 0;
};

static string subst(string t, const map<string, string> &kv) {
    for (auto &p : kv) { size_t q; while ((q = t.find(p.first)) != string::npos) t.replace(q, p.first.size(), p.second); }
    return t;
}

int main(int argc, char **argv) {
    if (argc < 8) { fprintf(stderr, "usage: g1serve2 code.txt perms.txt W split units.txt logdir 'checker template'\n"); return 1; }
    signal(SIGPIPE, SIG_IGN);
    mallopt(M_MMAP_THRESHOLD, 1 << 30); mallopt(M_TRIM_THRESHOLD, (int)std::min<long long>(envll("G1_TRIM_THRESHOLD_MB", 1024) << 20, 1LL << 30));   // reuse freed item buffers (no page-fault churn)
    // g1serve5: the 1 GB trim threshold + per-round copy threads (many glibc arenas) let freed out-of-order buffers ratchet RSS
    // up over hours (485 W24B6). Every G1_MALLOC_TRIM_SEC s (0 = off) the main loop returns free heap pages to the OS.
    double trim_sec = envll("G1_MALLOC_TRIM_SEC", 30), t_trim = 0, last_trim = 0; long long ntrim = 0;
    W = atoi(argv[3]); int split = atoi(argv[4]);
    if (int e = load_inputs(argv[1], argv[2])) return e;
    string logdir = argv[6], tmpl = argv[7];
    string tmpl_task = getenv("G1_TASK_TEMPLATE") ? string(getenv("G1_TASK_TEMPLATE")) : tmpl;
    int slots = envll("G1_SLOTS", 2); int prefetch = envll("G1_PREFETCH", 2);
    long long ahead = envll("G1_AHEAD", 64); long long aheadb = envll("G1_AHEADMB", 256) << 20;
    bool tl1s = envll("G1_TL1S", 1) != 0; size_t press_items = envll("G1_PRESS_ITEMS", 4096); size_t copy_threads = envll("G1_COPY_THREADS", 3);
    long long qcap = envll("G1_QMAXMB", 0) << 20;   // g1serve4: > 0 = do not launch a unit's items while its writer queue holds > qcap bytes
    vector<std::unique_ptr<Unit>> units;
    { FILE *f = fopen(argv[5], "r"); if (!f) return 5; char line[256];
      while (fgets(line, sizeof line, f)) { long long v[3]; int k = sscanf(line, "%lld %lld %lld", &v[0], &v[1], &v[2]); if (k <= 0) continue;
        auto u = std::make_unique<Unit>();
        if (k == 3) { u->r = (int)v[0]; u->A = v[1]; u->B = v[2]; }
        else if (k == 2) { u->range = true; u->ra = (int)v[0]; u->rb = (int)v[1]; u->r = u->ra; if (u->ra < 0 || u->rb < u->ra) return 6; }
        else return 6;
        units.push_back(std::move(u)); } fclose(f); }
    auto t0 = chrono::steady_clock::now();
    HThr h; hinit(h); std::map<int, vector<Item>> tasks; long long pre_nodes = 0;
    auto need = [&](int r) { if (r < 0 || r >= (int)roots.size()) exit(6); if (!tasks.count(r)) pre_nodes += prepass_root(h, r, split, tasks[r], getenv("G1_PREPASS")); };
    for (auto &u : units) {
        if (u->range) { for (int r = u->ra; r < u->rb; r++) { need(r); for (long long t = 0; t < (long long)tasks[r].size(); t++) u->seq.push_back({r, t}); } }
        else { need(u->r); long long n = tasks[u->r].size(); long long B = min(u->B, n), A = min(u->A, B); for (long long t = A; t < B; t++) u->seq.push_back({u->r, t}); }
        u->A = 0; u->B = u->seq.size(); u->troot.assign(u->B, -1); u->tstk.assign(u->B, {}); u->tcur.assign(u->B, -1);
    }
    fprintf(stderr, "units %zu slots %d prepass roots %zu nodes %lld format %s\n", units.size(), slots, tasks.size(), pre_nodes, tl1s ? "TL1S" : "TL1B");
    GpuCtx gx; if (int e = gx.init()) return e;
    gx.init_slots(envll("G1_NSLOT", 2) >= 2 ? 2 : 1);
    FILE *jl = fopen((logdir + "/units.jsonl").c_str(), "w"); if (!jl) return 7;
    std::mutex jmu; std::mutex smu; std::condition_variable scv; int free_slots = slots;
    // writer: one thread per active unit; writes queued chunks to the checker's stdin
    auto writer = [&](Unit *u) {
        char r3[16]; snprintf(r3, sizeof r3, "%03d", u->r);
        long long A0 = u->seq.empty() ? 0 : u->seq.front().second, B0 = u->seq.empty() ? 0 : u->seq.back().second + 1;
        string log = u->range ? logdir + "/u_" + to_string(u->ra) + "_" + to_string(u->rb) : logdir + "/u_" + to_string(u->r) + "_" + to_string(A0) + "_" + to_string(B0);
        string cmd = subst(u->range ? tmpl : tmpl_task, {{"{r3}", r3}, {"{r}", to_string(u->r)}, {"{A}", to_string(A0)}, {"{B}", to_string(B0)},
                                  {"{a}", to_string(u->ra)}, {"{b}", to_string(u->rb)}, {"{log}", log}});
        { std::unique_lock<std::mutex> lk(smu); scv.wait(lk, [&] { return free_slots > 0; }); free_slots--; }
        auto w0 = chrono::steady_clock::now();
        FILE *p = popen(cmd.c_str(), "w"); bool ok = p != nullptr;
        while (ok) {
            vector<uint8_t> c;
            { std::unique_lock<std::mutex> lk(u->mu); u->cv.wait(lk, [&] { return !u->q.empty() || u->all_queued; });
              if (u->q.empty()) break;
              c.swap(u->q.front()); u->q.pop_front(); u->qbytes -= c.size(); }
            if (!c.empty() && fwrite(c.data(), 1, c.size(), p) != c.size()) ok = false;
            u->bytes += c.size();
        }
        int st = p ? pclose(p) : -1;
        u->rc = (st >= 0 && WIFEXITED(st)) ? WEXITSTATUS(st) : 255; if (!ok) u->rc = 254;
        u->sec = chrono::duration<double>(chrono::steady_clock::now() - w0).count();
        { std::lock_guard<std::mutex> lk(smu); free_slots++; } scv.notify_all();
        { std::lock_guard<std::mutex> lk(jmu);
          if (u->range) fprintf(jl, "{\"roots_from\":%d,\"roots_to\":%d,\"tasks\":%lld,\"nodes\":%lld,\"bytes\":%lld,\"rc\":%d,\"sec\":%.2f,\"log\":\"%s\"}\n", u->ra, u->rb, u->B, u->nodes, u->bytes, u->rc, u->sec, log.c_str());
          else fprintf(jl, "{\"root\":%d,\"A\":%lld,\"B\":%lld,\"nodes\":%lld,\"bytes\":%lld,\"rc\":%d,\"sec\":%.2f,\"log\":\"%s\"}\n", u->r, A0, B0, u->nodes, u->bytes, u->rc, u->sec, log.c_str());
          fflush(jl); }
        u->finished = true;
    };
    std::unordered_map<long long, Rec> recs; long long nextid = 0; std::deque<long long> pending;
    vector<Unit *> active; vector<std::thread> threads; size_t nextunit = 0;
    long long gpu_nodes = 0, nsusp = 0, ncpu = 0, launches = 0, peak_buffered = 0; double idle_sec = 0, t_proc = 0;
    std::deque<int> busy_order;
    auto push = [&](Unit *u, vector<uint8_t> &&b) {   // queue bytes to the unit's writer (moved)
        if (b.empty()) return;
        { std::lock_guard<std::mutex> lk(u->mu); u->qbytes += b.size(); u->q.push_back(std::move(b)); }
        u->cv.notify_all();
    };
    // TL1B mode only: a task's whole frame, assembled once the task is complete
    std::function<void(long long, vector<uint8_t> &)> assemble = [&](long long id, vector<uint8_t> &v) {
        Rec &x = recs[id];
        v.insert(v.end(), x.bytes.begin(), x.bytes.end());
        { long long root = recs[id].root; active[recs[root].unit]->buffered -= x.bytes.size(); }
        if (x.state == 2) for (long long s : x.subs) assemble(s, v);
        recs.erase(id);
    };
    // TL1S: advance the unit's streaming task as far as its items are in order; when it finishes, the next task
    std::function<void(Unit *)> advance = [&](Unit *u) {
        while (u->cur < u->B) {
            long long t = u->cur;
            if (u->troot[t] < 0) return;   // not enqueued yet
            auto &stk = u->tstk[t]; long long cur = u->tcur[t] < 0 ? u->troot[t] : u->tcur[t];
            while (true) {
                Rec &x = recs[cur];
                if (x.state == 0) { u->tcur[t] = cur; return; }   // the next item in stream order is not done yet
                if (!x.written) {
                    if (x.parent < 0) { vector<uint8_t> hd = task_header(x.it); hd[3] = 'S'; push(u, std::move(hd)); }   // 'TL1S' header
                    u->buffered -= x.bytes.size(); push(u, std::move(x.bytes)); x.bytes = vector<uint8_t>(); x.written = true;
                }
                if (x.state == 2 && x.next_sub < x.subs.size()) { stk.push_back(cur); cur = x.subs[x.next_sub]; continue; }
                recs.erase(cur);   // fully written
                bool more = false;
                while (!stk.empty()) {
                    Rec &p = recs[stk.back()]; p.next_sub++;
                    if (p.next_sub < p.subs.size()) { cur = p.subs[p.next_sub]; more = true; break; }
                    recs.erase(stk.back()); stk.pop_back();
                }
                if (!more) break;   // the task's root is done
            }
            u->troot[t] = -1; u->tcur[t] = -1; u->cur++;
        }
    };
    std::unordered_map<long long, int> open_subs;   // TL1B mode: rec id -> number of incomplete subs
    std::function<void(long long)> complete = [&](long long id) {   // TL1B mode
        Rec &x = recs[id];
        if (x.parent >= 0) { if (--open_subs[x.parent] == 0) { open_subs.erase(x.parent); complete(x.parent); } return; }
        Unit *u = active[x.unit]; long long t = x.task;
        vector<uint8_t> v = task_header(x.it); assemble(id, v);
        // TL1B frames must stay in order: hold until all earlier tasks are queued
        uint64_t n = v.size(); vector<uint8_t> fr(8); for (int i = 0; i < 8; i++) fr[i] = (unsigned char)(n >> (8 * i));
        fr.insert(fr.end(), v.begin(), v.end());
        static std::unordered_map<Unit *, std::map<long long, vector<uint8_t>>> held;
        auto &H = held[u]; u->buffered += fr.size(); H[t].swap(fr);
        while (H.count(u->cur)) { u->buffered -= H[u->cur].size(); push(u, std::move(H[u->cur])); H.erase(u->cur); u->cur++; }
    };
    while (true) {
        for (size_t k = 0; k < active.size(); k++) if (active[k] && active[k]->finished) { threads[k].join(); active[k] = nullptr; }
        for (size_t k = 0; k < (size_t)(slots + prefetch) && nextunit < units.size(); k++) {
            if (k >= active.size()) { active.push_back(nullptr); threads.emplace_back(); }
            if (!active[k]) { Unit *u = units[nextunit++].get(); active[k] = u; threads[k] = std::thread(writer, u); }
        }
        bool any = false; for (auto *u : active) if (u) any = true;
        if (!any && nextunit >= units.size() && busy_order.empty()) break;
        // all tasks of a unit queued -> let its writer finish
        for (auto *u : active) if (u && u->cur >= u->B && !u->all_queued) { { std::lock_guard<std::mutex> lk(u->mu); u->all_queued = true; } u->cv.notify_all(); }
        // enqueue tasks within the look-ahead window (tasks ahead of the streaming one; bytes held below the cap)
        for (size_t k = 0; k < active.size(); k++) { Unit *u = active[k]; if (!u) continue;
            long long qb; { std::lock_guard<std::mutex> lk(u->mu); qb = u->qbytes; }
            while (u->next_enq < u->B && u->next_enq - u->cur < ahead && u->buffered + qb < aheadb) {
                long long id = nextid++; Rec &x = recs[id]; x.it = tasks[u->seq[u->next_enq].first][u->seq[u->next_enq].second]; x.unit = k; x.task = u->next_enq; x.root = id;
                u->troot[u->next_enq] = id; u->next_enq++; pending.push_back(id);
            } }
        // launch free slots; items of a unit whose held bytes exceed 2 x cap: only its streaming task's items
        { int nfree = 0; for (int i = 0; i < gx.nslot; i++) if (!gx.sl[i].busy) nfree++;
          for (int i = 0; i < gx.nslot && !pending.empty(); i++) { auto &S = gx.sl[i]; if (S.busy) continue;
            // memory pressure (a unit's held bytes above G1_AHEADMB): launch only its STREAMING task's items, and of
            // those only the G1_PRESS_ITEMS earliest in stream order, so the bytes that can be written next come first
            vector<long long> take, keep; size_t want = (nfree >= 2 && pending.size() > 1) ? (pending.size() + 1) / 2 : pending.size(); nfree--;
            std::unordered_map<Unit *, vector<long long>> pressed;
            // g1serve4 backpressure: a unit whose checker is behind (writer queue above G1_QMAXMB) gets no launches until it drains,
            // so its RAM stays ~ AHEADMB + QMAXMB + one launch (without it the streaming task keeps filling the queue)
            std::unordered_map<Unit *, bool> stalled;
            if (qcap > 0) for (auto *u : active) if (u) { std::lock_guard<std::mutex> lk(u->mu); stalled[u] = u->qbytes > qcap; }
            for (long long id : pending) {
                long long root = recs[id].root;
                Unit *u = active[recs[root].unit];
                if (qcap > 0 && stalled[u]) { keep.push_back(id); continue; }
                if (u->buffered > aheadb) { if (recs[root].task == u->cur) pressed[u].push_back(id); else keep.push_back(id); continue; }
                if (take.size() >= want) keep.push_back(id); else take.push_back(id);
            }
            for (auto &pr : pressed) {
                auto &v = pr.second; std::sort(v.begin(), v.end(), [&](long long a, long long b) { return recs[a].key < recs[b].key; });
                for (size_t k = 0; k < v.size(); k++) (k < press_items ? take : keep).push_back(v[k]);
            }
            pending.assign(keep.begin(), keep.end());
            if (take.empty()) continue;
            S.ids = take; vector<const Item *> its; for (long long id : S.ids) its.push_back(&recs[id].it);
            gx.launch_async(S, its); launches++; busy_order.push_back(i); } }
        if (busy_order.empty()) { usleep(2000); idle_sec += 0.002; continue; }
        int si = busy_order.front(); busy_order.pop_front(); auto &S = gx.sl[si]; gx.finish(S);
        auto tp0 = chrono::steady_clock::now();
        vector<long long> front; vector<Item> subs; vector<Unit *> touched;
        struct CopyJob { Rec *x; const unsigned char *b; size_t len; Unit *u; }; vector<CopyJob> jobs;   // TL1S: copies done in parallel below
        for (size_t q = 0; q < S.ids.size(); q++) {
            long long id = S.ids[q]; Res r = S.hres[q]; const unsigned char *b = S.harena + r.off;
            if (r.status == 0 || r.status == 4) { front.push_back(id); continue; }
            long long root = recs[id].root;
            Unit *u = active[recs[root].unit]; Rec &x = recs[id];
            if (r.status == 1) { if (tl1s) jobs.push_back({&x, b, (size_t)r.len, u}); else x.bytes.assign(b, b + r.len); x.state = 1; x.nodes = r.nodes; gpu_nodes += r.nodes; u->nodes += r.nodes; }
            else if (r.status == 2) {
                parse_susp(x.it, b, r, subs);
                if (tl1s) jobs.push_back({&x, b, (size_t)r.len, u}); else x.bytes.assign(b, b + r.len); x.state = 2; x.nodes = r.nodes; gpu_nodes += r.nodes; u->nodes += r.nodes; nsusp++;
                for (size_t k = 0; k < subs.size(); k++) { long long sid = nextid++; Rec &y = recs[sid]; y.it = subs[k]; y.parent = id; y.root = recs[id].root; y.key = recs[id].key; y.key.push_back((uint16_t)k); recs[id].subs.push_back(sid); front.push_back(sid); }
                if (!tl1s) open_subs[id] = subs.size();
            } else {
                setup_item(h, x.it); vector<Seg> sg(1); vector<Item> dummy; h.mode = 1; h.segs = &sg; h.cuts = &dummy; long long n0 = h.nodes;
                hdfs(h); x.bytes = sg[0].b; x.state = 1; x.nodes = h.nodes - n0; u->nodes += x.nodes; ncpu++;
            }
            if (!tl1s || r.status == 3 || r.status == 5) u->buffered += recs[id].bytes.size();
            touched.push_back(u);
            if (!tl1s && recs[id].state == 1) complete(id);
        }
        if (!jobs.empty()) {   // parallel copy of the result bytes out of the pinned arena (the host's main cost)
            size_t tot = 0; for (auto &j : jobs) tot += j.len;
            int nt = (int)std::min<size_t>(copy_threads, std::max<size_t>(1, tot >> 24));   // >= 16 MB per thread
            auto work = [&](size_t a, size_t e) { for (size_t k = a; k < e; k++) jobs[k].x->bytes.assign(jobs[k].b, jobs[k].b + jobs[k].len); };
            if (nt <= 1) work(0, jobs.size());
            else { vector<std::thread> th; size_t per = tot / nt, acc = 0, start = 0;
                for (size_t k = 0; k < jobs.size(); k++) { acc += jobs[k].len; if (acc >= per && (int)th.size() < nt - 1) { th.emplace_back(work, start, k + 1); start = k + 1; acc = 0; } }
                work(start, jobs.size()); for (auto &t : th) t.join(); }
            for (auto &j : jobs) j.u->buffered += j.len;
        }
        if (tl1s) { std::sort(touched.begin(), touched.end()); touched.erase(std::unique(touched.begin(), touched.end()), touched.end()); for (auto *u : touched) advance(u); }
        for (auto *u : active) if (u && u->buffered > peak_buffered) peak_buffered = u->buffered;
        for (auto it = front.rbegin(); it != front.rend(); ++it) pending.push_front(*it);
        t_proc += chrono::duration<double>(chrono::steady_clock::now() - tp0).count();
        if (trim_sec > 0) { double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            if (el - last_trim >= trim_sec) { auto q0 = chrono::steady_clock::now(); malloc_trim(0); t_trim += chrono::duration<double>(chrono::steady_clock::now() - q0).count(); last_trim = el; ntrim++; } }
    }
    for (auto &t : threads) if (t.joinable()) t.join();
    fclose(jl);
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    long long tn = 0, tb = 0; int bad = 0; for (auto &u : units) { tn += u->nodes; tb += u->bytes; if (u->rc != 0) bad++; }
    fprintf(stderr, "TIMING nslot %d prep %.2f wait %.2f d2h %.2f proc %.2f idle %.2f peak_unit_buffered_MB %.1f trims %lld trim_sec %.2f\n", gx.nslot, gx.t_prep, gx.t_wait, gx.t_d2h, t_proc, idle_sec, peak_buffered / 1e6, ntrim, t_trim);
    fprintf(stderr, "SUMMARY units %zu bad %d task_nodes %lld bytes %lld gpu_nodes %lld kernel_sec %.2f launches %lld suspensions %lld cpu_items %lld wall %.2f (%.3g nodes/s delivered)\n",
            units.size(), bad, tn, tb, gpu_nodes, gx.ksec_total, launches, nsusp, ncpu, sec, tn / sec);
    return bad ? 2 : 0;
}
