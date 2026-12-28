// Level 1 of the two-level search: enumerate, up to a verified column-permutation group G, ALL
// "strongly minimal" logicals y of a small code (H, L): H y = 0, L y != 0, |y| <= W, and no nonempty
// proper subset y0 of y has H y0 = 0.
//
// Why strongly minimal suffices (see NOTES.md / TWOLEVEL.md): for any logical x, an inclusion-minimal subset
// y of x with H y = 0, L y != 0 has no nonempty proper subset y0 with H y0 = 0 (if L y0 != 0, y0 is a smaller
// logical subset; if L y0 = 0, y \ y0 is).
//
// Search = the probe's connected-cluster B&B (branch on an odd detector, sibling exclusion, disjoint
// packing bound), with orbit rooting: ord(c) = orbit index; root rep_i, allowed {c != rep_i : ord(c) >= i}.
// For strongly minimal y, every partial set C subset of y reached by the search with H C = 0 equals y, so a
// closed node is recorded (if L C != 0) or pruned (L C = 0 cannot be inside a strongly minimal logical) and
// the search never needs to extend a closed node.
// Each find is canonicalised: min over g in G of sorted(g(C)); output = the distinct canonical forms.
//
// usage: e1enum code.txt perms.txt W threads outfile (env E1_SPLIT=depth for task splitting)
// e1q = e1tr4 + (a) qubit-exclusive children for stabilizer codes (QGROUP3=1: column 3q+t is in group q; a child
// that picks c hides c's still-available group-mates for its subtree only; roots and task resumes hide the group-mates
// of every chosen column; this is Code/ExecQ.lean kids1q / rootSt1q exactly), (b) logical masks of any width
// (input: per column `w d1..dw k l1..lk`, the logical rows as an index list).
// e1tr4 = e1tr3 + streaming (two-gross rerun; nothing about the search changes):
// E1_COUNT=1 print the per-root task counts after the prepasses, as JSON on stdout, and exit
// E1_PREPASS=DIR (with E1_COUNT) also write each root's prepass trace to DIR/l1_pre_rootIII.bin;
// these files are frozen inputs: one prepass per root for all of its units
// E1_STREAM=1 E1_ROOT=i E1_FROM=a E1_TO=b (threads must be 1) write to stdout, as frames (u64 little-endian
// length, then the bytes): the traces of root i's tasks a..b-1 (local index, prepass order), and nothing else
// (the prepass is NOT streamed: the checker reads the frozen prepass file); the skeleton file holds this unit's finds; the summary goes to stderr.
// e1c = quotient-packed direct_pack_q.cpp + circuit-DEM input:
// (1) input checks: detector ids in 0..nd-1 and logical ids in 0..no-1, no duplicate in a column (else rc 2); ng >= 1 (else rc 4);
// (2) MIS conflicts use the column groups: c/3 with QGROUP3, else the column itself (identity groups);
// (3) the producer-side "row-induced" perm guard is skipped for the identity permutation (it exits 8 on DEMs with
// empty or repeated detector rows even for the identity; the checker's groupQOK checks every witness anyway);
// (4) s = 2 Q leaves only when the available columns have <= 4096 distinct fingerprints: the checker's pairsF table
// (TwoLevel/QuotCore.lean, 4096 slots) rejects beyond that, so such a leaf would be refused;
// (5) E1_STREAMALL=1 E1_FROM=a E1_TO=b (threads 1): one process writes the frames of ALL tasks of roots a..b-1 to
// stdout, root by root in prepass order (E1_PREPASS=DIR may be given too: the prepass files of every root).
// With QGROUP3=1 and at most 4096 distinct fingerprints, (1)-(4) change no byte: the 485 W=10 regression gate.
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <chrono>
#include <set>
#include <omp.h>
#include "manifest.hpp"
#ifdef QUOT
#include "quotient_local.hpp"
packing_quotient_local::Index *QIDX = nullptr;
#endif
using namespace std;
typedef uint64_t u64;

int nd, no, nc, W, NW; long long TAGS[128];
vector<vector<int>> cdet, dcol;
vector<vector<u64>> cobs; int LW = 1; static bool QG3 = false;
vector<vector<int>> G;  // permutations of columns
vector<int> ordk;

struct Thr {
#ifdef QUOT
    packing_quotient_local::Workspace qws; long long qcalls = 0, qcuts = 0;
#endif
    vector<u64> T; long long s1cuts = 0, s1skip = 0, s1cand = 0; vector<u64> cmark; u64 cep = 0; vector<u64> dsmark; vector<uint8_t> dstat; vector<int> usedd;
    vector<int> pack; vector<vector<int>> dom; vector<u64> dmark; u64 dep = 0; vector<vector<pair<int,int>>> dvars; vector<int> touched; long long s0cuts = 0;
    vector<uint8_t> st; vector<int> cnt; vector<u64> S; vector<int> chosen;
    vector<u64> used_mark; u64 used_epoch = 0; long long nodes = 0;
    vector<vector<int>> finds; long long nfind = 0;
    vector<pair<int,int>> gsteps; int gtd = 0; vector<uint8_t> tr; int zd = -1; long long ntag[128] = {0};  // TRACE (pilot)
    int gen_depth = 0; vector<int> sibex; vector<pair<vector<int>, vector<int>>> *tasks = nullptr;
    vector<int> xc; vector<int> xpos; vector<vector<u64>> xadj; vector<int> xbest, xcur; long long xsteps = 0; long long xgain = 0;
};
static bool TRACE = false;
static bool STREAM = false; static long long SROOT = -1, SFROM = 0, STO = 0;
static bool STREAMALL = false;   // e1c (5)
static bool TL1S = getenv("E1_TL1S") != nullptr;   // e1c (6): stream frames as TL1S ('TL1S' + the same header and records, no length)
static void frame_out(const std::vector<uint8_t> &b) {
    if (TL1S) {
        if (b.size() < 4 || b[0] != 'T' || b[1] != 'L' || b[2] != '1' || b[3] != 'B') { fprintf(stderr, "FATAL TL1S: not a TL1B task frame\n"); exit(22); }
        static const unsigned char mg[4] = {'T', 'L', '1', 'S'};
        if (fwrite(mg, 1, 4, stdout) != 4 || fwrite(b.data() + 4, 1, b.size() - 4, stdout) != b.size() - 4 || fflush(stdout) != 0) { fprintf(stderr, "FATAL stream write\n"); exit(22); }
        return;
    }
    uint64_t n = b.size(); unsigned char h[8]; for (int i = 0; i < 8; i++) h[i] = (unsigned char)(n >> (8 * i));
    if (fwrite(h, 1, 8, stdout) != 8 || fwrite(b.data(), 1, n, stdout) != n || fflush(stdout) != 0) { fprintf(stderr, "FATAL stream write\n"); exit(22); }
}
static inline void put(Thr &t, unsigned long long x) { while (x >= 128) { t.tr.push_back((uint8_t)(x | 128)); x >>= 7; } t.tr.push_back((uint8_t)x); }
static inline void tag(Thr &t, char c) { t.ntag[(int)c]++; if (TRACE) t.tr.push_back((uint8_t)c); }
static inline void putv(Thr &t, unsigned long long x) { if (TRACE) put(t, x); }
static inline void flip(Thr &t, int c) { for (int d : cdet[c]) t.S[d >> 6] ^= 1ULL << (d & 63); }
static inline void excl(Thr &t, int c) { t.st[c] = 2; for (int d : cdet[c]) t.cnt[d]--; }
static inline void unexcl(Thr &t, int c) { t.st[c] = 0; for (int d : cdet[c]) t.cnt[d]++; }

int lower_bound_pack(Thr &t, int bud) {
    static thread_local vector<pair<int, int>> v; v.clear(); t.pack.clear();
    for (int w = 0; w < NW; w++) { u64 x = t.S[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; int d = w * 64 + b; v.push_back({t.cnt[d], d}); } }
    if (v.empty()) return 0;
    sort(v.begin(), v.end());
    if (v[0].first == 0) { t.zd = v[0].second; return 1 << 20; }
    if (++t.used_epoch == 0) abort();
    int pk = 0;
    for (auto &pr : v) {
        int d = pr.second; bool ok = true;
        for (int c : dcol[d]) if (t.st[c] == 0 && t.used_mark[c] == t.used_epoch) { ok = false; break; }
        if (!ok) continue;
        for (int c : dcol[d]) if (t.st[c] == 0) t.used_mark[c] = t.used_epoch;
        t.pack.push_back(d);
        if (++pk > bud) return pk;
    }
    return pk;
}

// Rule S1 (slack 1): greedy packing of size b-1 (b = budget). A completion R, |R| <= b, has an odd number of
// columns in each N_i, so either R = {x_1..x_{b-1}} (S0 CSP) or R = {x_1..x_{b-1}, E} with E free, E not in any
// N_i (else that N_i would hold 2). For every detector d touched by no domain column, the final parity is
// [E covers d], so E must cover exactly the odd untouched detectors and no even untouched one. If the S0 CSP is
// infeasible and some odd detector is untouched, the candidates E are the free columns through it; prune iff
// every candidate violates the untouched rule or its CSP (targets S xor D(E)) is infeasible.
bool s1_prune(Thr &t);
// Rule S0 (slack 0): the greedy packing delta_1..delta_b has size b = remaining budget. Any completion R with
// |R| <= b, H R = S (S = odd detectors of C) has an odd number (>= 1) of columns in each N_i (free columns through
// delta_i; pairwise disjoint), hence exactly one in each and none elsewhere. So R = {x_1..x_b}, x_i in N_i, and
// for every detector d: #{i : x_i covers d} = [d in S] (mod 2). Generalized arc consistency on these parity
// constraints never removes a value used by a solution; if a domain empties (or an odd detector is touched by
// no domain), no completion exists and the node is pruned. Returns true iff pruned.
bool s0_prune(Thr &t, int E = -1) {
    int b = t.pack.size();
    auto &D = t.dom; D.resize(b);
    for (int i = 0; i < b; i++) { D[i].clear(); for (int c : dcol[t.pack[i]]) if (t.st[c] == 0) D[i].push_back(c); }
    // per touched detector: entries (variable i, # columns of D_i covering d)
    if (++t.dep == 0) abort();
    t.touched.clear();
    for (int i = 0; i < b; i++) for (int c : D[i]) for (int d : cdet[c]) {
        if (t.dmark[d] != t.dep) { t.dmark[d] = t.dep; t.dvars[d].clear(); t.touched.push_back(d); }
        auto &en = t.dvars[d];
        if (en.empty() || en.back().first != i) en.push_back({i, 1}); else en.back().second++;
    }
    // targets: S xor D(E)
    t.T.assign(t.S.begin(), t.S.end());
    if (E >= 0) for (int d : cdet[E]) t.T[d >> 6] ^= 1ULL << (d & 63);
    t.usedd.clear(); t.gsteps.clear(); t.gtd = 0;
    for (int w = 0; w < NW; w++) { u64 x = t.T[w]; while (x) { int bb = __builtin_ctzll(x); x &= x - 1; int d = w * 64 + bb; if (t.dmark[d] != t.dep) { t.usedd.push_back(d); t.gtd = d; return true; } } }
    bool changed = true;
    while (changed) {
        changed = false;
        for (int d : t.touched) {
            auto &en = t.dvars[d];
            int tgt = (t.T[d >> 6] >> (d & 63)) & 1;
            int nfree = 0, fixedpar = 0, fv = -1;
            for (auto &pr : en) { if (pr.second == 0) continue; if (pr.second < (int)D[pr.first].size()) { nfree++; fv = pr.first; if (nfree >= 2) break; } else fixedpar ^= 1; }
            if (nfree >= 2) continue;
            if (nfree == 0) { if (fixedpar != tgt) { t.usedd.push_back(d); t.gtd = d; return true; } continue; }
            int need = tgt ^ fixedpar; auto &Dv = D[fv]; size_t k = 0;
            for (size_t q = 0; q < Dv.size(); q++) {
                int c = Dv[q]; bool cov = false; for (int dd : cdet[c]) if (dd == d) { cov = true; break; }
                if ((int)cov == need) { Dv[k++] = c; continue; }
                // remove c from D_fv: decrement its detectors' counts for variable fv
                for (int dd : cdet[c]) for (auto &pr : t.dvars[dd]) if (pr.first == fv) { pr.second--; break; }
            }
            if (k != Dv.size()) { t.gsteps.push_back({d, fv}); t.usedd.push_back(d); Dv.resize(k); changed = true; if (k == 0) { t.gtd = d; return true; } }
        }
    }
    return false;
}

vector<int> canon(const vector<int> &C, int *arg = nullptr) {
    vector<int> best, im(C.size()); int gi = 0;
    for (auto &p : G) {
        for (size_t i = 0; i < C.size(); i++) im[i] = p[C[i]];
        sort(im.begin(), im.end());
        if (best.empty() || im < best) { best = im; if (arg) *arg = gi; }
        gi++;
    }
    return best;
}

// EXACT=1 (untrusted, producer only): when the greedy packing is short of the bound by at most one, search exactly
// (bounded DFS, EXACT_STEPS) for a larger pairwise-disjoint set of odd detectors; the checker re-verifies any packing.
static int EXACT = -1; static long long EXACT_STEPS = 4000;
// e1p2 = pkg code_bnb.cpp + MIS=1: the sibling's exact/threshold maximum
// packing (exact/threshold MIS packing), run when the greedy packing is short of the budget, BEFORE EXACT.
// Conflicts = "share a candidate qubit" (an independent set is then also column-disjoint: checker-valid).
// MISSLACK = s: run the B&B only if its clique-cover bound reaches budget - s.
static bool MIS = getenv("MIS") != nullptr; static int MISSLACK = getenv("MISSLACK") ? atoi(getenv("MISSLACK")) : 0;
static long long MISCALLS = 0, MISGAIN = 0;
static void mis_rec(const u64 *adj, u64 P, int cur, u64 chosen, int target, int &best, u64 &bs) {
    if (best >= target) return;
    if (!P) { if (cur > best) { best = cur; bs = chosen; } return; }
    if (cur + __builtin_popcountll(P) <= best) return;
    int v = -1, bd = 1 << 30;
    for (u64 x = P; x; x &= x - 1) { int u = __builtin_ctzll(x); int d = __builtin_popcountll(adj[u] & P); if (d < bd) { bd = d; v = u; if (!d) break; } }
    mis_rec(adj, P & ~adj[v] & ~(1ull << v), cur + 1, chosen | (1ull << v), target, best, bs);
    if (bd > 0) mis_rec(adj, P & ~(1ull << v), cur, chosen, target, best, bs);
}
int mis_pack(Thr &t, int r, int lb) {
    int lst[64]; int k = 0;
    for (int w = 0; w < NW; w++) { u64 x = t.S[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; if (k >= 64) return -1; lst[k++] = w * 64 + b; } }
    static thread_local vector<u64> qmk; static thread_local vector<int> tq; static thread_local vector<u64> tm;
    size_t nq = QG3 ? (size_t)nc / 3 + 1 : (size_t)nc;   // e1c (2): identity groups unless QGROUP3
    if (qmk.size() < nq) qmk.assign(nq, 0);
    tq.clear(); tm.clear();
    u64 adj[64];
    for (int i = 0; i < k; i++) { adj[i] = 0; int lastq = -1; for (int c : dcol[lst[i]]) { if (t.st[c] != 0) continue; int q = QG3 ? c / 3 : c; if (q == lastq) continue; lastq = q; if (!qmk[q]) tq.push_back(q); qmk[q] |= 1ull << i; } }
    u64 all = k == 64 ? ~0ull : ((1ull << k) - 1);
    for (int q : tq) { u64 m = qmk[q]; tm.push_back(m); for (u64 u = m; u; u &= u - 1) adj[__builtin_ctzll(u)] |= m; qmk[q] = 0; }
    for (int i = 0; i < k; i++) adj[i] &= ~(1ull << i);
    MISCALLS++;
    {   u64 P = all, S = 0; int sz = 0;
        while (P) { int v = -1, bd = 1 << 30;
            for (u64 x = P; x; x &= x - 1) { int u = __builtin_ctzll(x); int d = __builtin_popcountll(adj[u] & P); if (d < bd) { bd = d; v = u; if (!d) break; } }
            S |= 1ull << v; sz++; P &= ~adj[v] & ~(1ull << v); }
        if (sz > lb) { t.pack.clear(); for (u64 u = S; u && (int)t.pack.size() <= r; u &= u - 1) t.pack.push_back(lst[__builtin_ctzll(u)]); if (sz >= r) return sz; lb = sz; }
    }
    u64 unc = all; int cover = 0;
    while (unc && cover < r) {
        int bt = -1, bc = 0;
        for (size_t q = 0; q < tm.size(); q++) { int pc = __builtin_popcountll(tm[q] & unc); if (pc > bc) { bc = pc; bt = q; } }
        if (bc <= 1) { cover += __builtin_popcountll(unc); unc = 0; break; }
        unc &= ~tm[bt]; cover++;
    }
    int ub = !unc ? cover : r;
    if (ub < r - MISSLACK || ub <= lb) return lb;
    int best = lb; u64 bs = 0;
    mis_rec(adj, all, 0, 0, ub, best, bs);
    if (!bs) return lb;
    t.pack.clear(); for (u64 u = bs; u && (int)t.pack.size() <= r; u &= u - 1) t.pack.push_back(lst[__builtin_ctzll(u)]);
    return best;
}

static bool xdfs(Thr &t, int i, int need, vector<u64> &allowed) {
    if ((int)t.xcur.size() >= need) { t.xbest = t.xcur; return true; }
    if (++t.xsteps > EXACT_STEPS) return false;
    int nc = t.xc.size();
    int remain = 0; for (int j = i; j < nc; j++) if ((allowed[j >> 6] >> (j & 63)) & 1) remain++;
    if ((int)t.xcur.size() + remain < need) return false;
    for (int j = i; j < nc; j++) {
        if (!((allowed[j >> 6] >> (j & 63)) & 1)) continue;
        vector<u64> nxt(allowed.size());
        for (size_t w = 0; w < allowed.size(); w++) nxt[w] = allowed[w] & ~t.xadj[j][w];
        nxt[j >> 6] &= ~(1ULL << (j & 63));
        t.xcur.push_back(t.xc[j]);
        if (xdfs(t, j + 1, need, nxt)) return true;
        t.xcur.pop_back();
        if (t.xsteps > EXACT_STEPS) return false;
        remain--; if ((int)t.xcur.size() + remain < need) return false;
    }
    return false;
}
static bool exact_pack(Thr &t, int need) {
    // candidates: odd detectors with at least one available column, by increasing count
    t.xc.clear();
    for (int w = 0; w < NW; w++) { u64 x = t.S[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; int d = w * 64 + b; if (t.cnt[d] > 0) t.xc.push_back(d); } }
    if ((int)t.xc.size() < need) return false;
    sort(t.xc.begin(), t.xc.end(), [&](int a, int b) { return t.cnt[a] < t.cnt[b] || (t.cnt[a] == t.cnt[b] && a < b); });
    int nc = t.xc.size(), nw = (nc + 63) / 64;
    if ((int)t.xpos.size() < nd) t.xpos.assign(nd, -1);
    for (int j = 0; j < nc; j++) t.xpos[t.xc[j]] = j;
    t.xadj.assign(nc, vector<u64>(nw, 0));
    for (int j = 0; j < nc; j++) for (int c : dcol[t.xc[j]]) if (t.st[c] == 0) for (int e : cdet[c]) {
        int k = t.xpos[e]; if (k >= 0 && k != j && (t.S[e >> 6] >> (e & 63) & 1)) { t.xadj[j][k >> 6] |= 1ULL << (k & 63); }
    }
    vector<u64> allowed(nw, 0); for (int j = 0; j < nc; j++) allowed[j >> 6] |= 1ULL << (j & 63);
    t.xcur.clear(); t.xsteps = 0;
    bool ok = xdfs(t, 0, need, allowed);
    for (int j = 0; j < nc; j++) t.xpos[t.xc[j]] = -1;
    return ok;
}

// e1p3 : e1p2 + quotient leaf 'Q' (Code-Q/src/e1qq.cpp 5a972490, FPQ, non-QFIRST placement: after S0,
// slack bud - pk <= 2, QMIN 0), enabled by env QUOT=1. Untrusted; checked by Code v2 node1qq (Code-Q codecheck).
static bool QUOTQ = getenv("QUOT") != nullptr;
// e1p4: + QHINT=1 -> v2-b record 'Q' n d.. k (row key)^k: the pivot rows of fpq_cut's elimination with their keys
// (as code_bnb_q.cpp, env QHINT).
static bool QHINT = getenv("QHINT") != nullptr; static long long QSL[3]; static long long QCALLS = 0, QCUTS = 0;
static long long QCAP = 0;   // e1c (4): s = 2 leaves refused for the checker's 4096-slot table
// FPQ: native fingerprint quotient test (the decision rule of the Lean quotCheck, with a key built by lowest-pivot
// elimination of the domain differences; non-pivot rows get the shared PRNG key dflt(d) = mix(HSEED ^ d) >> 2).
// Untrusted: the checker recomputes / re-verifies everything. Returns true iff the node is cut at slack s.
static const u64 HSEED = 0x243f6a8885a308d3ull;
static inline u64 mix64(u64 x) { x += 0x9e3779b97f4a7c15ull; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ull; x = (x ^ (x >> 27)) * 0x94d049bb133111ebull; return x ^ (x >> 31); }
static inline u64 dflt(int d) { return mix64(HSEED ^ (u64)d) >> 2; }
struct FpqWS { std::vector<int> loc, rows, dom, doff; std::vector<u64> basis, key, kl, v, fps; std::vector<char> piv; std::vector<u64> hk; std::vector<uint32_t> he; uint32_t ep = 0; long long calls = 0, cuts = 0; };
static thread_local FpqWS FW;
bool fpq_cut(Thr &t, int s, std::vector<std::pair<int, u64>> *hint) {
    FpqWS &w = FW; w.calls++;
    if (w.loc.size() != (size_t)nd) { w.loc.assign(nd, -1); w.key.resize(nd); for (int d = 0; d < nd; d++) w.key[d] = dflt(d); }
    w.dom.clear(); w.doff.assign(1, 0); w.rows.clear();
    for (int d : t.pack) {
        for (int c : dcol[d]) if (t.st[c] == 0) w.dom.push_back(c);
        if ((int)w.dom.size() == w.doff.back()) { for (int r : w.rows) w.loc[r] = -1; return false; }
        w.doff.push_back(w.dom.size());
    }
    for (int c : w.dom) for (int r : cdet[c]) if (w.loc[r] < 0) { w.loc[r] = w.rows.size(); w.rows.push_back(r); }
    int L = w.rows.size(), nw = (L + 63) / 64;
    w.basis.assign((size_t)L * nw, 0); w.piv.assign(L, 0); w.v.assign(nw, 0);
    for (size_t i = 0; i + 1 < w.doff.size(); i++) {
        int b = w.dom[w.doff[i]];
        for (int q = w.doff[i] + 1; q < w.doff[i + 1]; q++) {
            std::fill(w.v.begin(), w.v.end(), 0);
            for (int r : cdet[w.dom[q]]) { int k = w.loc[r]; w.v[k >> 6] ^= 1ull << (k & 63); }
            for (int r : cdet[b]) { int k = w.loc[r]; w.v[k >> 6] ^= 1ull << (k & 63); }
            int word = 0;
            while (true) {
                while (word < nw && !w.v[word]) word++;
                if (word == nw) break;
                int p = word * 64 + __builtin_ctzll(w.v[word]);
                if (!w.piv[p]) { w.piv[p] = 1; for (int k = word; k < nw; k++) w.basis[(size_t)p * nw + k] = w.v[k]; break; }
                for (int k = word; k < nw; k++) w.v[k] ^= w.basis[(size_t)p * nw + k];
            }
        }
    }
    w.kl.assign(L, 0);
    for (int p = L - 1; p >= 0; p--) {
        if (!w.piv[p]) { w.kl[p] = dflt(w.rows[p]); continue; }
        u64 z = 0; int word = p >> 6;
        for (int k = word; k < nw; k++) { u64 x = w.basis[(size_t)p * nw + k]; if (k == word) x &= ~(1ull << (p & 63)); while (x) { int j = k * 64 + __builtin_ctzll(x); x &= x - 1; z ^= w.kl[j]; } }
        w.kl[p] = z;
    }
    for (int p = 0; p < L; p++) { w.key[w.rows[p]] = w.kl[p]; if (hint && w.piv[p]) hint->push_back({w.rows[p], w.kl[p]}); }
    auto fp = [&](int c) { u64 z = 0; for (int r : cdet[c]) z ^= w.key[r]; return z; };
    u64 goal = 0;
    for (int x = 0; x < NW; x++) { u64 m = t.S[x]; while (m) { int d = x * 64 + __builtin_ctzll(m); m &= m - 1; goal ^= w.key[d]; } }
    for (size_t i = 0; i + 1 < w.doff.size(); i++) goal ^= fp(w.dom[w.doff[i]]);
    bool cut = goal != 0;
    if (cut && s == 1) {
        for (int c = 0; c < nc; c++) if (t.st[c] == 0 && fp(c) == goal) { cut = false; break; }
    } else if (cut && s >= 2) {
        size_t H = 1; while (H < 4 * (size_t)nc) H <<= 1;
        if (w.hk.size() != H) { w.hk.assign(H, 0); w.he.assign(H, 0); w.fps.assign(nc, 0); }
        if (++w.ep == 0) { std::fill(w.he.begin(), w.he.end(), 0); w.ep = 1; }
        long long ndist = 0;   // e1c (4): distinct available fingerprints (the checker's pairsF holds at most 4096)
        for (int c = 0; c < nc; c++) if (t.st[c] == 0) {
            u64 f = fp(c); w.fps[c] = f;
            if (f == goal) { cut = false; break; }
            size_t h = (f * 0x9e3779b97f4a7c15ull) >> 40 & (H - 1);
            while (w.he[h] == w.ep && w.hk[h] != f) h = (h + 1) & (H - 1);
            if (w.he[h] != w.ep) ndist++;
            w.he[h] = w.ep; w.hk[h] = f;
        }
#ifdef NOCAP
        if (false) {   // DIAGNOSIS build e1c_nocap only (node counts; it refuses every trace output, see main)
#else
        if (cut && ndist > 4096) {
#endif
            cut = false;
#pragma omp atomic
            QCAP++;
        }
        for (int c = 0; c < nc && cut; c++) if (t.st[c] == 0) {
            u64 g = w.fps[c] ^ goal; size_t h = (g * 0x9e3779b97f4a7c15ull) >> 40 & (H - 1);
            while (w.he[h] == w.ep) { if (w.hk[h] == g) { cut = false; break; } h = (h + 1) & (H - 1); }
        }
    }
    for (int r : w.rows) { w.key[r] = dflt(r); w.loc[r] = -1; }
    if (cut) w.cuts++;
    return cut;
}
void dfs(Thr &t) {
    t.nodes++;
    bool empty = true; for (int w = 0; w < NW; w++) if (t.S[w]) { empty = false; break; }
    if (empty) {
        bool o = false; for (int w = 0; w < LW && !o; w++) { u64 x = 0; for (int c : t.chosen) x ^= cobs[c][w]; if (x) o = true; }
        if (o) { int gi = 0; t.nfind++; t.finds.push_back(canon(t.chosen, &gi)); tag(t, 'E'); putv(t, gi); } else tag(t, 'Z');
        return;
    }
    int bud = W - (int)t.chosen.size();
    if (bud <= 0) { tag(t, 'W'); return; }
    int pk = lower_bound_pack(t, bud);
    if (MIS && pk != (1 << 20) && pk < bud) { int no = 0; for (int w = 0; w < NW; w++) no += __builtin_popcountll(t.S[w]);
        if (no >= bud) { int m = mis_pack(t, bud, pk); if (m > pk) { MISGAIN++; pk = m; } } }
    if (EXACT < 0) { EXACT = getenv("EXACT") ? 1 : 0; if (getenv("EXACT_STEPS")) EXACT_STEPS = atoll(getenv("EXACT_STEPS")); }
    if (EXACT && pk != (1 << 20) && pk <= bud && pk >= bud - 1 && bud > 0) {
        if (exact_pack(t, pk + 1)) { t.pack = t.xbest; pk = pk + 1; t.xgain++; }
    }
    if (pk > bud) {
        if (pk == (1 << 20)) { tag(t, 'K'); putv(t, t.zd); }
        else { tag(t, 'P'); putv(t, t.pack.size()); for (int d : t.pack) putv(t, d); }
        return;
    }
#ifndef NOS0
    if (pk == bud && s0_prune(t)) { t.s0cuts++; tag(t, 'S'); putv(t, t.pack.size()); for (int d : t.pack) putv(t, d);
        putv(t, t.gsteps.size()); for (auto &st : t.gsteps) { putv(t, st.first); putv(t, st.second); } putv(t, t.gtd); return; }
#endif
#ifdef S1
    if (pk == bud - 1 && pk > 0 && s1_prune(t)) { t.s1cuts++; return; }
#endif
#ifdef QUOT
    if (bud - pk <= 2) { t.qcalls++; auto r = packing_quotient_local::evaluate_packing(*QIDX, t.qws, t.S, t.st, t.pack, bud); if (r.cut) { t.qcuts++; return; } }
#endif
    if (QUOTQ && bud - pk <= 2 && bud - pk >= 0) {
        std::vector<std::pair<int, u64>> qh; bool rc = fpq_cut(t, bud - pk, QHINT ? &qh : nullptr);
        if (rc) {
#pragma omp atomic
            QCUTS++;
#pragma omp atomic
            QSL[bud - pk]++;
#ifdef NEGTEST
            // test build only (e1c_neg): corrupt the NEG_AT-th emitted Q record (0-based, in emission order):
            // NEG=key flip bit 0 of the first hint key NEG=big first hint key := 2^62 (out of the 62-bit range)
            // NEG=slack drop the last packed detector (slack + 1) NEG=asP tag 'P' instead of 'Q'
            // NEG=dup repeat the first packed detector NEG=nohint hint count 0 (keys = the default key)
            static long long qseen = 0; static const char *NEGM = getenv("NEG"); static long long NEGAT = getenv("NEG_AT") ? atoll(getenv("NEG_AT")) : 0;
            if (NEGM && qseen++ == NEGAT) {
                std::string m = NEGM; std::vector<int> pk = t.pack;
                if (m == "slack" && !pk.empty()) pk.pop_back();
                if (m == "slack2" && pk.size() >= 2) { pk.pop_back(); pk.pop_back(); }   // slack 1 -> 3: must reject
                if (m == "dup" && !pk.empty()) pk.push_back(pk[0]);
                if (m == "key" && !qh.empty()) qh[0].second ^= 1;
                if (m == "big" && !qh.empty()) qh[0].second = 1ULL << 62;
                if (m == "nohint") qh.clear();
                bool changed = m == "asP" || pk != t.pack || (m == "nohint" && QHINT) || ((m == "key" || m == "big") && !qh.empty());
                fprintf(stderr, "NEGTEST %s %s at Q record %lld (pack %zu -> %zu, hint %zu)\n", NEGM, changed ? "applied" : "noop", NEGAT, t.pack.size(), pk.size(), qh.size());
                tag(t, m == "asP" ? 'P' : 'Q'); putv(t, pk.size()); for (int d : pk) putv(t, d);
                if (QHINT && m != "asP") { putv(t, qh.size()); for (auto &pr : qh) { putv(t, pr.first); putv(t, pr.second); } } return;
            }
#endif
            tag(t, 'Q'); putv(t, t.pack.size()); for (int d : t.pack) putv(t, d);
            if (QHINT) { putv(t, qh.size()); for (auto &pr : qh) { putv(t, pr.first); putv(t, pr.second); } } return; } }
    if (t.gen_depth && (int)t.chosen.size() == t.gen_depth) { t.tasks->push_back({t.chosen, t.sibex}); tag(t, 'X'); return; }
    int best = -1, bc = 1 << 30;
    for (int w = 0; w < NW; w++) { u64 x = t.S[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; int d = w * 64 + b; if (t.cnt[d] < bc) { bc = t.cnt[d]; best = d; } } }
    if (bc == 0) { tag(t, 'K'); putv(t, best); return; }
    vector<int> br; for (int c : dcol[best]) if (t.st[c] == 0) br.push_back(c);
    tag(t, 'B'); putv(t, best);
    vector<int> ex;
    for (int c : br) {
        excl(t, c); t.st[c] = 1; t.chosen.push_back(c); flip(t, c);
        int qx[2], nq = 0;   // qubit-exclusive child (ExecQ kids1q): hide the still-available group-mates of c
        if (QG3) for (int k = 0; k < 3; k++) { int o = (c / 3) * 3 + k; if (o != c && o < (int)t.st.size() && t.st[o] == 0) { excl(t, o); qx[nq++] = o; } }
        dfs(t);
        for (int j = 0; j < nq; j++) unexcl(t, qx[j]);
        flip(t, c); t.chosen.pop_back();
        t.st[c] = 2; ex.push_back(c); t.sibex.push_back(c);
    }
    for (int c : ex) { unexcl(t, c); t.sibex.pop_back(); }
}

// S1 as ONE CSP: variables x_1..x_{b-1} (domains N_i) plus X with domain {none} + candidate extras (free columns
// outside every N_i whose detectors are all domain-touched or odd). "none" covers nothing. GAC on the parity
// constraints (every detector touched by any variable, plus odd detectors touched by none -> infeasible).
// Every completion of weight <= b is a solution (case (a): X = none; case (b): X = E), so wipe-out => prune.
// S1 (slack 1). Case (a): R = representatives only (S0 CSP). If its GAC fails, let U = detectors at which a
// filtering step or the failure happened. Case (b): R = representatives + E, E free and outside every N_i.
// The CSP of case (b) differs from (a) only in the targets of the detectors of E. If E touches no detector of U,
// every step of the failing derivation is still valid (each step depends only on its detector's target and on
// the current domains, which start identical), so (b) with E fails too. Hence only E touching U are tested,
// each by a full GAC (singleton consistency). Prune iff all fail.
bool s1_prune(Thr &t) {
    if (!s0_prune(t)) return false;  // case (a) feasible
    vector<int> U = t.usedd;
    int b = t.pack.size();
    if (++t.cep == 0) abort();
    for (int i = 0; i < b; i++) for (int c : dcol[t.pack[i]]) t.cmark[c] = t.cep;  // domain columns (and dedup)
    vector<int> cand;
    for (int d : U) for (int c : dcol[d]) if (t.st[c] == 0 && t.cmark[c] != t.cep) { t.cmark[c] = t.cep; cand.push_back(c); }
    t.s1cand += cand.size();
    for (int c : cand) if (!s0_prune(t, c)) return false;
    return true;
}
// Knuth probe (ESTIMATE ONLY): same node rule as dfs; returns estimated subtree size of the current node along one
// random path (state is restored by the caller re-running setup).
#include <random>
double probe(Thr &t, std::mt19937_64 &rng) {
    double wgt = 1, est = 0;
    while (true) {
        est += wgt;
        bool empty = true; for (int w = 0; w < NW; w++) if (t.S[w]) { empty = false; break; }
        if (empty) return est;
        int bud = W - (int)t.chosen.size();
        if (bud <= 0) return est;
        int pk = lower_bound_pack(t, bud);
        if (pk > bud) return est;
#ifndef NOS0
        if (pk == bud && s0_prune(t)) return est;
#endif
#ifdef S1
        if (pk == bud - 1 && pk > 0 && s1_prune(t)) return est;
#endif
#ifdef QUOT
        if (bud - pk <= 2) { auto r = packing_quotient_local::evaluate_packing(*QIDX, t.qws, t.S, t.st, t.pack, bud); if (r.cut) return est; }
#endif
        int best = -1, bc = 1 << 30;
        for (int w = 0; w < NW; w++) { u64 x = t.S[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; int d = w * 64 + b; if (t.cnt[d] < bc) { bc = t.cnt[d]; best = d; } } }
        if (bc == 0) return est;
        vector<int> br; for (int c : dcol[best]) if (t.st[c] == 0) br.push_back(c);
        int j = rng() % br.size();
        for (int q = 0; q <= j; q++) excl(t, br[q]);
        int c = br[j]; t.st[c] = 1; t.chosen.push_back(c); flip(t, c);
        wgt *= br.size();
    }
}
int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: e1enum code.txt perms.txt W threads outfile\n"); return 1; }
    remove((std::string(argv[5]) + ".manifest").c_str());  // never leave a stale manifest next to a new output
    FILE *f = fopen(argv[1], "r"); W = atoi(argv[3]); int nthr = atoi(argv[4]);
    if (fscanf(f, "%d %d %d", &nd, &no, &nc) != 3) return 2;
    LW = (no + 63) / 64; if (LW < 1) LW = 1; QG3 = getenv("QGROUP3") != nullptr;
    cdet.resize(nc); cobs.assign(nc, vector<u64>(LW, 0)); dcol.resize(nd);
    for (int c = 0; c < nc; c++) {
        int w; if (fscanf(f, "%d", &w) != 1 || w < 0 || w > nd) return 2; cdet[c].resize(w);
        for (int i = 0; i < w; i++) { if (fscanf(f, "%d", &cdet[c][i]) != 1 || cdet[c][i] < 0 || cdet[c][i] >= nd) { fprintf(stderr, "FATAL: col %d detector out of range\n", c); return 2; } }
        { vector<int> s = cdet[c]; sort(s.begin(), s.end()); if (adjacent_find(s.begin(), s.end()) != s.end()) { fprintf(stderr, "FATAL: col %d repeats a detector\n", c); return 2; } }   // e1c (1)
        for (int d : cdet[c]) dcol[d].push_back(c);
        int k; if (fscanf(f, "%d", &k) != 1 || k < 0 || k > no) return 2;
        for (int i = 0; i < k; i++) { int j; if (fscanf(f, "%d", &j) != 1 || j < 0 || j >= no) return 2;
            if ((cobs[c][j >> 6] >> (j & 63)) & 1) { fprintf(stderr, "FATAL: col %d repeats a logical\n", c); return 2; }   // e1c (1)
            cobs[c][j >> 6] |= 1ULL << (j & 63); }
    }
    fclose(f);
    FILE *g = fopen(argv[2], "r"); int ng, npc; if (!g || fscanf(g, "%d %d", &ng, &npc) != 2 || npc != nc || ng < 1) return 4;   // e1c (1): ng >= 1
    G.assign(ng, vector<int>(nc));
    for (auto &p : G) for (auto &x : p) if (fscanf(g, "%d", &x) != 1) return 4;
    for (auto &p : G) { vector<char> seen(nc, 0); for (int x : p) { if (x < 0 || x >= nc || seen[x]) { fprintf(stderr, "FATAL: perms.txt has a non-permutation\n"); return 4; } seen[x] = 1; } }   // e1c (1)
    fclose(g);
    // orbits under G (G is a group: closure checked by the prep script); ord = orbit index by min member
    // every permutation must be induced by a row permutation of THIS code (guards against pairing the perms with a
    // different column order of the same code): column c -> p[c] must map detector sets consistently.
    {   vector<int> rowmap(nd);
        for (auto &p : G) {
            {   bool id = true; for (int c = 0; c < nc && id; c++) id = p[c] == c;   // e1c (3): the identity is row-induced
                if (id) continue; }
            fill(rowmap.begin(), rowmap.end(), -1);
            for (int c = 0; c < nc; c++) {
                if (cdet[c].size() != cdet[p[c]].size()) { fprintf(stderr, "perm not row-induced\n"); exit(8); }
            }
            // derive row map from single-row incidences: row d -> the row r such that dcol[r] = p(dcol[d])
            for (int d = 0; d < nd; d++) {
                vector<int> im; for (int c : dcol[d]) im.push_back(p[c]); sort(im.begin(), im.end());
                int r = -1;
                for (int c : im) { for (int dd : cdet[c]) { vector<int> v = dcol[dd]; sort(v.begin(), v.end()); if (v == im) { r = dd; break; } } if (r >= 0) break; }
                if (r < 0) { fprintf(stderr, "perm not row-induced (row %d)\n", d); exit(8); }
                rowmap[d] = r;
            }
            for (int c = 0; c < nc; c++) { vector<int> a, b2; for (int d : cdet[c]) a.push_back(rowmap[d]); sort(a.begin(), a.end()); b2 = cdet[p[c]]; sort(b2.begin(), b2.end()); if (a != b2) { fprintf(stderr, "perm not row-induced (col %d)\n", c); exit(8); } }
        }
    }
    ordk.assign(nc, -1); vector<int> roots;
    for (int c = 0; c < nc; c++) if (ordk[c] < 0) { int id = roots.size(); roots.push_back(c); for (auto &p : G) ordk[p[c]] = id; }
    for (int c = 0; c < nc; c++) { bool any = false; for (u64 x : cobs[c]) any |= x != 0; if (cdet[c].empty() && any) fprintf(stderr, "weight-1 logical col %d\n", c); }
    if (getenv("ORB_ORDER")) { vector<int> rk; if (!parse_orb_order(getenv("ORB_ORDER"), (int)roots.size(), rk)) { fprintf(stderr, "FATAL: ORB_ORDER must be a permutation of 0..%zu\n", roots.size() - 1); return 7; } for (int c = 0; c < nc; c++) ordk[c] = rk[ordk[c]];
        vector<int> nr(roots.size()); for (size_t j = 0; j < roots.size(); j++) nr[rk[j]] = roots[j]; roots = nr; }
    NW = (nd + 63) / 64;
#ifdef QUOT
    QIDX = new packing_quotient_local::Index(nd, cdet);
#endif
    if (getenv("KNUTH")) {  // estimate mode: KNUTH=probes_per_root
        long long P = atoll(getenv("KNUTH")); double tot = 0; vector<double> per(roots.size(), 0), per2(roots.size(), 0);
        omp_set_num_threads(nthr);
        for (size_t ri = 0; ri < roots.size(); ri++) {
            int r = roots[ri]; double sum = 0, sum2 = 0;
#pragma omp parallel reduction(+ : sum, sum2)
            {
                Thr t; t.cmark.assign(nc, 0); t.dsmark.assign(nd, 0); t.dstat.assign(nd, 0); t.dmark.assign(nd, 0); t.dvars.resize(nd);
                t.st.assign(nc, 0); t.cnt.assign(nd, 0); t.S.assign(NW, 0); t.used_mark.assign(nc, 0);
                std::mt19937_64 rng(1234567ULL * (ri + 1) + 7919ULL * omp_get_thread_num());
#pragma omp for schedule(dynamic, 16)
                for (long long p = 0; p < P; p++) {
                    for (int c = 0; c < nc; c++) t.st[c] = (ordk[c] >= ordk[r] && c != r) ? 0 : 2;
                    for (int d = 0; d < nd; d++) { int k = 0; for (int c : dcol[d]) k += t.st[c] == 0; t.cnt[d] = k; }
                    fill(t.S.begin(), t.S.end(), 0); t.chosen.assign(1, r); flip(t, r);
                    double e = probe(t, rng); sum += e; sum2 += e * e;
                }
            }
            per[ri] = sum / P; per2[ri] = (sum2 / P - per[ri] * per[ri]) / P; tot += per[ri];
        }
        double v = 0; for (double x : per2) v += x;
        printf("KNUTH W=%d probes/root %lld est_nodes %.3e +- %.2e per-root:", W, P, tot, sqrt(v)); for (double x : per) printf(" %.2e", x); printf("\n");
        return 0;
    }
#ifdef NOCAP
    if (getenv("TRACE") || getenv("E1_STREAM") || getenv("E1_STREAMALL") || getenv("E1_PREPASS") || getenv("E1_COUNT")) { fprintf(stderr, "FATAL: e1c_nocap is a diagnosis build (node counts only): no trace output\n"); return 9; }
#endif
    TRACE = getenv("TRACE") != nullptr;
    STREAM = getenv("E1_STREAM") != nullptr;
    STREAMALL = getenv("E1_STREAMALL") != nullptr;   // e1c (5)
    if (getenv("E1_PREPASS")) {
        if (!(getenv("E1_COUNT") || STREAMALL) || TRACE) { fprintf(stderr, "FATAL: E1_PREPASS needs E1_COUNT or E1_STREAMALL, and no TRACE dir\n"); return 9; }
        TRACE = true;
    }
    if (STREAMALL) {
        if (STREAM || !getenv("E1_FROM") || !getenv("E1_TO") || nthr != 1 || getenv("TRACE") || getenv("E1_TASKMOD") || getenv("E1_COUNT")) { fprintf(stderr, "FATAL: E1_STREAMALL needs E1_FROM, E1_TO, threads 1, no E1_STREAM / TRACE dir / E1_COUNT / sampling\n"); return 9; }
        SFROM = atoll(getenv("E1_FROM")); STO = atoll(getenv("E1_TO")); TRACE = true;
    }
    if (STREAM) {
        if (!getenv("E1_ROOT") || !getenv("E1_FROM") || !getenv("E1_TO") || nthr != 1 || TRACE || getenv("E1_TASKMOD")) { fprintf(stderr, "FATAL: E1_STREAM needs E1_ROOT, E1_FROM, E1_TO, threads 1, no TRACE dir, no sampling\n"); return 9; }
        SROOT = atoll(getenv("E1_ROOT")); SFROM = atoll(getenv("E1_FROM")); STO = atoll(getenv("E1_TO")); TRACE = true;
    }
    int split = getenv("E1_SPLIT") ? atoi(getenv("E1_SPLIT")) : 0;
    vector<pair<vector<int>, vector<int>>> tasks; vector<int> task_root;
    vector<vector<int>> allf; long long nfind = 0, nodes = 0;
    auto t0 = chrono::steady_clock::now();
    omp_set_num_threads(nthr);
    long long s0c = 0, s1c = 0, s1s = 0, s1cd = 0, qc = 0, qk = 0;
#pragma omp parallel reduction(+ : nfind, nodes, s0c, s1c, s1s, s1cd, qc, qk)
    {
        Thr t; t.dsmark.assign(nd, 0); t.dstat.assign(nd, 0); t.cmark.assign(nc, 0); t.dmark.assign(nd, 0); t.dvars.resize(nd); t.st.assign(nc, 0); t.cnt.assign(nd, 0); t.S.assign(NW, 0); t.used_mark.assign(nc, 0);
        auto setup = [&](int r) {
            for (int c = 0; c < nc; c++) t.st[c] = (ordk[c] >= ordk[r] && c != r && !(QG3 && c / 3 == r / 3)) ? 0 : 2;
            for (int d = 0; d < nd; d++) { int k = 0; for (int c : dcol[d]) k += t.st[c] == 0; t.cnt[d] = k; }
            fill(t.S.begin(), t.S.end(), 0); t.chosen.assign(1, r); t.sibex.clear(); flip(t, r);
        };
#pragma omp single
        {
            for (size_t i = 0; i < roots.size(); i++) {
                if (split > 1) {
                    setup(roots[i]); vector<pair<vector<int>, vector<int>>> tk; t.tasks = &tk; t.gen_depth = split;
                    t.tr.clear(); if (TRACE) { const char *mg = "TL1P"; t.tr.insert(t.tr.end(), mg, mg + 4); put(t, i); }
                    dfs(t); t.gen_depth = 0;
                    if (getenv("E1_PREPASS")) { char fn[4096]; snprintf(fn, sizeof fn, "%s/l1_pre_root%03zu.bin", getenv("E1_PREPASS"), i); FILE *tf = fopen(fn, "wb"); if (!tf || fwrite(t.tr.data(), 1, t.tr.size(), tf) != t.tr.size() || fclose(tf)) { fprintf(stderr, "FATAL prepass write\n"); exit(21); } }
                    else if (STREAM || STREAMALL) { /* the prepass is a frozen file, not streamed */ }
                    else if (TRACE) { char fn[4096]; snprintf(fn, sizeof fn, "%s/l1_pre_root%03zu.bin", getenv("TRACE"), i); FILE *tf = fopen(fn, "wb"); if (!tf || fwrite(t.tr.data(), 1, t.tr.size(), tf) != t.tr.size() || fclose(tf)) { fprintf(stderr, "FATAL trace write\n"); exit(21); } }
                    for (auto &x : tk) { tasks.push_back(x); task_root.push_back(i); }
                } else { tasks.push_back({{roots[i]}, {}}); task_root.push_back(i); }
            }
            fprintf(stderr, "roots %zu tasks %zu\n", roots.size(), tasks.size());
            if (getenv("E1_COUNT")) {
                printf("{\"roots\":%zu,\"tasks\":[", roots.size());
                for (size_t i = 0; i < roots.size(); i++) { long long k = 0; for (int r : task_root) k += (r == (int)i); printf("%s%lld", i ? "," : "", k); }
                printf("]}\n"); exit(0);
            }
        }
        vector<long long> loc_of(tasks.size()); { vector<long long> seen(roots.size(), 0); for (size_t q = 0; q < tasks.size(); q++) loc_of[q] = seen[task_root[q]]++; }
        long long tmod = getenv("E1_TASKMOD") ? atoll(getenv("E1_TASKMOD")) : 1;  // sampling only (NOT a proof when > 1)
#pragma omp for schedule(dynamic, 1)
        for (size_t ti = 0; ti < tasks.size(); ti++) {
            if ((long long)(ti % tmod) != (getenv("E1_TASKOFF") ? atoll(getenv("E1_TASKOFF")) : 0)) continue;
            if (STREAM && (task_root[ti] != SROOT || loc_of[ti] < SFROM || loc_of[ti] >= STO)) continue;
            if (STREAMALL && (task_root[ti] < SFROM || task_root[ti] >= STO)) continue;   // e1c (5)
            long long nodes_before = t.nodes;
            setup(roots[task_root[ti]]);
            for (int c : tasks[ti].second) excl(t, c);
            for (size_t q = 1; q < tasks[ti].first.size(); q++) { int c = tasks[ti].first[q]; excl(t, c); t.st[c] = 1; t.chosen.push_back(c); flip(t, c); }
            if (QG3) for (int c : tasks[ti].first) for (int k = 0; k < 3; k++) { int o = (c / 3) * 3 + k; if (o != c && o < nc && t.st[o] == 0) excl(t, o); }
            t.tr.clear(); if (TRACE) { const char *mg = "TL1B"; t.tr.insert(t.tr.end(), mg, mg + 4); put(t, task_root[ti]); put(t, tasks[ti].first.size()); for (int c : tasks[ti].first) put(t, c); put(t, tasks[ti].second.size()); for (int c : tasks[ti].second) put(t, c); }
            dfs(t);
            if (STREAM || STREAMALL) { frame_out(t.tr); fprintf(stderr, "task %d %lld nodes %lld bytes %zu\n", task_root[ti], loc_of[ti], t.nodes - nodes_before, t.tr.size()); }
            else if (TRACE) { size_t loc = 0; for (size_t q = 0; q < ti; q++) loc += (task_root[q] == task_root[ti]); char fn[4096]; if (split > 1) snprintf(fn, sizeof fn, "%s/l1_r%03d_t%06zu.bin", getenv("TRACE"), task_root[ti], loc); else snprintf(fn, sizeof fn, "%s/l1_task%06zu.bin", getenv("TRACE"), ti); FILE *tf = fopen(fn, "wb"); if (!tf || fwrite(t.tr.data(), 1, t.tr.size(), tf) != t.tr.size() || fclose(tf)) { fprintf(stderr, "FATAL trace write\n"); exit(21); } }
        }
#pragma omp critical
        for (int q = 0; q < 128; q++) TAGS[q] += t.ntag[q];
        nfind += t.nfind; nodes += t.nodes; s0c += t.s0cuts; s1c += t.s1cuts; s1s += t.s1skip; s1cd += t.s1cand;
#ifdef QUOT
        qc += t.qcalls; qk += t.qcuts;
#endif
#pragma omp critical
        for (auto &x : t.finds) allf.push_back(x);
    }
    sort(allf.begin(), allf.end()); allf.erase(unique(allf.begin(), allf.end()), allf.end());
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    vector<long long> byw(W + 1, 0); for (auto &x : allf) byw[x.size()]++;
    FILE *o = fopen(argv[5], "w");
    for (auto &x : allf) { fprintf(o, "%zu", x.size()); for (int c : x) fprintf(o, " %d", c); fprintf(o, "\n"); }
    if (fclose(o) != 0) { fprintf(stderr, "FATAL: write\n"); return 20; }
    {   long long tm = getenv("E1_TASKMOD") ? atoll(getenv("E1_TASKMOD")) : 1;
        write_level1_manifest(argv[5], argv[1], argv[2], W, nodes, allf.size(), tm == 1, std::string("e1s0") + (getenv("ORB_ORDER") ? std::string(" ORB_ORDER=") + getenv("ORB_ORDER") : std::string(""))); }
    FILE *so = (STREAM || STREAMALL) ? stderr : stdout;
    fprintf(so, "W=%d nodes %lld finds %lld distinct_orbits %zu sec %.2f byweight", W, nodes, nfind, allf.size(), sec);
    for (int w = 1; w <= W; w++) if (byw[w]) fprintf(so, " %d:%lld", w, byw[w]);
    fprintf(so, " s0cuts %lld s1cuts %lld s1_noF %lld s1cand %lld qcalls %lld qcuts %lld\n", s0c, s1c, s1s, s1cd, qc, qk);
    fprintf(so, "MIS calls %lld gains %lld Q cuts %lld slack %lld/%lld/%lld qcap %lld\n", MISCALLS, MISGAIN, QCUTS, QSL[0], QSL[1], QSL[2], QCAP);
    fprintf(so, "TAGS"); for (int q = 0; q < 128; q++) if (TAGS[q]) fprintf(so, " %c:%lld", q, TAGS[q]); fprintf(so, "\n");
    return 0;
}
