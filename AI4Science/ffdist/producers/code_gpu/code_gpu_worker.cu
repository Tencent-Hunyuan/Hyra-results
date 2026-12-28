// GPU trace PRODUCER for the qubit-exclusive L1 search (UNTRUSTED; only the Lean checker's verdict counts).
// Goal: emit the SAME byte stream as the CPU producer `code_bnb`
// in its E1_STREAM mode: per task a frame (u64 LE length, then 'TL1B' varint root, |chosen|, chosen, |sibex|, sibex,
// then the DFS records B/E/Z/W/K/P/S). The node rule is a line-by-line port of e1q's dfs / lower_bound_pack / s0_prune
// (same packing order (cnt, d), same branch detector, same sequential GAC => same S0 derivation records).
//
// Work split: the CPU prepass (exactly e1q's, gen depth = SPLIT) gives the tasks. Each task is an ITEM (root, chosen,
// sibex). A GPU thread runs an item's DFS into its scratch buffer; if the item exceeds the byte cap or node budget it
// is aborted and the host RE-SPLITS it: a CPU DFS from the item state down DELTA more levels, where every node that
// would branch at the cut depth becomes a sub-item (no record is written for it by the CPU; the sub-item's stream starts
// with that node's own records). Records are in preorder, so splicing the sub-item streams back into the parent's
// segments reproduces the plain DFS stream byte for byte. An item that reaches a find (E record) is rerun on the CPU.
//
// Flags (env): QEXCL=1 qubit-exclusive children (other columns of the qubit c/3 hidden in the child, as e1q);
// ROOTQ=1 also drop the root's own qubit group from the root avail (ExecQ rootSt1q);
// TASKQ=1 re-hide qubit-mates of the chosen columns when a task is set up (ExecQ snapshot semantics).
// usage: g1q code.txt perms.txt W split outfile.frames [root|-1 (all)] [from] [to]
// env G1_GPU (0), G1_BLOCKS, G1_THREADS, G1_CAP (scratch bytes / thread), G1_BUDGET (nodes / item), G1_DELTA (2),
// G1_ARENA (bytes), G1_CPUONLY=1 (reference: run every item on the CPU).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>
#include <functional>
#include <memory>
#include <cuda_runtime.h>
#include "manifest.hpp"
using namespace std;
typedef unsigned long long u64;

#ifndef CW
#define CW 24      // column bitset words (1536 cols)
#endif
#ifndef DW
#define DW 7       // detector bitset words (448 dets)
#endif
#define CDMAX 8    // column weight
#define DDMAX 16   // detector degree
#ifndef WMAX
#define WMAX 30
#endif
#define EMAX (WMAX * DDMAX * CDMAX)   // S0 (detector, variable) entries
#define SMAX (WMAX * DDMAX)           // S0 steps (each removes >= 1 value)
#define NMAX (DW * 64)

#define CK(x) do { cudaError_t e = (x); if (e != cudaSuccess) { fprintf(stderr, "CUDA %s at %d\n", cudaGetErrorString(e), __LINE__); exit(1); } } while (0)

int nd, no, nc, W, NW;
vector<vector<int>> cdet, dcol; vector<vector<u64>> cobs; int LW = 1; vector<vector<int>> G; vector<int> ordk;
#ifndef LWMAX
#define LWMAX 8   // logical mask words on the GPU (<= 512 logical rows)
#endif
static bool QEXCL = false, ROOTQ = false, TASKQ = false, MIS = false; static int MISSLACK = 0;
// MIS = exact/threshold maximum packing, run when the greedy
// packing is below the budget: conflict graph "share a candidate qubit" on the odd detectors (<= 64), min-degree
// greedy, qubit-clique-cover upper bound, bitmask B&B up to that bound. An independent set of this graph is also
// column-disjoint, so P/S records stay checker-valid.

// ============================================================================================================
// HOST: line-by-line e1q dfs, with three output modes (prepass with X cuts; full; re-split into sub-items).
// ============================================================================================================
struct Item { int root; vector<int> chosen, sibex; int qfrom; };  // root = root index (orbit), chosen[0] = root column;
// under QEXCL the qubit-mates of chosen[q], q >= qfrom, are hidden in the item state (e1q: mates of a task's own chosen
// columns are NOT hidden unless TASKQ, but mates of columns chosen inside the task are)
struct Seg { vector<uint8_t> b; long long sub = -1; };  // bytes, then (optionally) sub-item id
struct HThr {
    vector<u64> T; vector<int> pack; vector<vector<int>> dom; vector<u64> dmark; u64 dep = 0; vector<vector<pair<int,int>>> dvars; vector<int> touched;
    vector<uint8_t> st; vector<int> cnt; vector<u64> S; vector<int> chosen; vector<u64> used_mark; u64 used_epoch = 0; long long nodes = 0;
    vector<pair<int,int>> gsteps; int gtd = 0; int zd = -1; vector<int> usedd;
    int mode = 0;  // 0 prepass (X tag at cut), 1 full (no cut), 2 re-split (cut -> sub-item)
    int gen_depth = 0; vector<int> sibex; vector<Item> *cuts = nullptr; vector<Seg> *segs = nullptr; int itroot = 0;
    long long ncut = 0;
    vector<uint8_t> &tr() { return segs->back().b; }
    int qfrom = 1;
    vector<int> xc; vector<int> xpos; vector<vector<u64>> xadj; vector<int> xbest, xcur; long long xsteps = 0;
};
static inline void put(vector<uint8_t> &v, unsigned long long x) { while (x >= 128) { v.push_back((uint8_t)(x | 128)); x >>= 7; } v.push_back((uint8_t)x); }
static inline void tag(HThr &t, char c) { t.tr().push_back((uint8_t)c); }
static inline void putv(HThr &t, unsigned long long x) { put(t.tr(), x); }
static inline void flip(HThr &t, int c) { for (int d : cdet[c]) t.S[d >> 6] ^= 1ULL << (d & 63); }
static inline void excl(HThr &t, int c) { t.st[c] = 2; for (int d : cdet[c]) t.cnt[d]--; }
static inline void unexcl(HThr &t, int c) { t.st[c] = 0; for (int d : cdet[c]) t.cnt[d]++; }

static void mis_rec(const u64 *adj, u64 P, int cur, u64 chosen, int target, int &best, u64 &bs) {
    if (best >= target) return;
    if (!P) { if (cur > best) { best = cur; bs = chosen; } return; }
    if (cur + __builtin_popcountll(P) <= best) return;
    int v = -1, bd = 1 << 30;
    for (u64 x = P; x; x &= x - 1) { int u = __builtin_ctzll(x); int d = __builtin_popcountll(adj[u] & P); if (d < bd) { bd = d; v = u; if (!d) break; } }
    mis_rec(adj, P & ~adj[v] & ~(1ull << v), cur + 1, chosen | (1ull << v), target, best, bs);
    if (bd > 0) mis_rec(adj, P & ~(1ull << v), cur, chosen, target, best, bs);
}
int mis_pack(HThr &t, int r, int lb) {
    int lst[64]; int k = 0;
    for (int w = 0; w < NW; w++) { u64 x = t.S[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; if (k >= 64) return -1; lst[k++] = w * 64 + b; } }
    static thread_local vector<u64> qmk; static thread_local vector<int> tq; static thread_local vector<u64> tm;
    if (qmk.size() < (size_t)nc / 3 + 1) qmk.assign(nc / 3 + 1, 0);
    tq.clear(); tm.clear();
    u64 adj[64];
    for (int i = 0; i < k; i++) { adj[i] = 0; int lastq = -1; for (int c : dcol[lst[i]]) { if (t.st[c] != 0) continue; int q = c / 3; if (q == lastq) continue; lastq = q; if (!qmk[q]) tq.push_back(q); qmk[q] |= 1ull << i; } }
    u64 all = k == 64 ? ~0ull : ((1ull << k) - 1);
    for (int q : tq) { u64 m = qmk[q]; tm.push_back(m); for (u64 u = m; u; u &= u - 1) adj[__builtin_ctzll(u)] |= m; qmk[q] = 0; }
    for (int i = 0; i < k; i++) adj[i] &= ~(1ull << i);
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
// EXACT=1 (pkg code_bnb.cpp, verbatim): when the greedy packing is short of the bound by at most one, search exactly
// (bounded DFS, EXACT_STEPS) for a larger pairwise-disjoint set of odd detectors.
static bool EXACT = false; static long long EXACT_STEPS = 4000;
static bool xdfs(HThr &t, int i, int need, vector<u64> &allowed) {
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
static bool exact_pack(HThr &t, int need) {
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
int lower_bound_pack0(HThr &t, int bud);
// greedy (e1q), then MIS (sibling, if enabled, when short of the budget), then EXACT (pkg e1q, if enabled)
int lower_bound_pack(HThr &t, int bud) {
    int pk = lower_bound_pack0(t, bud);
    if (MIS && pk < bud) { int no = 0; for (int w = 0; w < NW; w++) no += __builtin_popcountll(t.S[w]);
        if (no >= bud) { int m = mis_pack(t, bud, pk); if (m > pk) pk = m; } }
    if (EXACT && pk != (1 << 20) && pk <= bud && pk >= bud - 1 && bud > 0) {
        if (exact_pack(t, pk + 1)) { t.pack = t.xbest; pk = pk + 1; }
    }
    return pk;
}
int lower_bound_pack0(HThr &t, int bud) {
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
bool s0_prune(HThr &t) {
    int b = t.pack.size();
    auto &D = t.dom; D.resize(b);
    for (int i = 0; i < b; i++) { D[i].clear(); for (int c : dcol[t.pack[i]]) if (t.st[c] == 0) D[i].push_back(c); }
    if (++t.dep == 0) abort();
    t.touched.clear();
    for (int i = 0; i < b; i++) for (int c : D[i]) for (int d : cdet[c]) {
        if (t.dmark[d] != t.dep) { t.dmark[d] = t.dep; t.dvars[d].clear(); t.touched.push_back(d); }
        auto &en = t.dvars[d];
        if (en.empty() || en.back().first != i) en.push_back({i, 1}); else en.back().second++;
    }
    t.T.assign(t.S.begin(), t.S.end());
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
// QUOT=1: quotient leaf 'Q' n d.. (Code-Q/src/e1qq.cpp 5a972490, FPQ, after S0 at slack bud - pk <= 2), verbatim:
static bool QUOTQ = false, QHINT = false;   // QHINT: v2-b record, + k (row key)^k pivot keys
// FPQ: native fingerprint quotient test (the decision rule of the Lean quotCheck, with a key built by lowest-pivot
// elimination of the domain differences; non-pivot rows get the shared PRNG key dflt(d) = mix(HSEED ^ d) >> 2).
// Untrusted: the checker recomputes / re-verifies everything. Returns true iff the node is cut at slack s.
static const u64 HSEED = 0x243f6a8885a308d3ull;
static inline u64 mix64(u64 x) { x += 0x9e3779b97f4a7c15ull; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ull; x = (x ^ (x >> 27)) * 0x94d049bb133111ebull; return x ^ (x >> 31); }
static inline u64 dflt(int d) { return mix64(HSEED ^ (u64)d) >> 2; }
struct FpqWS { std::vector<int> loc, rows, dom, doff; std::vector<u64> basis, key, kl, v, fps; std::vector<char> piv; std::vector<u64> hk; std::vector<uint32_t> he; uint32_t ep = 0; long long calls = 0, cuts = 0; };
static thread_local FpqWS FW;
bool fpq_cut(HThr &t, int s, std::vector<std::pair<int, u64>> *hint) {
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
        for (int c = 0; c < nc; c++) if (t.st[c] == 0) {
            u64 f = fp(c); w.fps[c] = f;
            if (f == goal) { cut = false; break; }
            size_t h = (f * 0x9e3779b97f4a7c15ull) >> 40 & (H - 1);
            while (w.he[h] == w.ep && w.hk[h] != f) h = (h + 1) & (H - 1);
            w.he[h] = w.ep; w.hk[h] = f;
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
void hdfs(HThr &t) {
    t.nodes++;
    bool empty = true; for (int w = 0; w < NW; w++) if (t.S[w]) { empty = false; break; }
    if (empty) {
        bool o = false; for (int w = 0; w < LW && !o; w++) { u64 x = 0; for (int c : t.chosen) x ^= cobs[c][w]; if (x) o = true; }
        if (o) { int gi = 0; canon(t.chosen, &gi); tag(t, 'E'); putv(t, gi); } else tag(t, 'Z');
        return;
    }
    int bud = W - (int)t.chosen.size();
    if (bud <= 0) { tag(t, 'W'); return; }
    int pk = lower_bound_pack(t, bud);
    if (pk > bud) {
        if (pk == (1 << 20)) { tag(t, 'K'); putv(t, t.zd); }
        else { tag(t, 'P'); putv(t, t.pack.size()); for (int d : t.pack) putv(t, d); }
        return;
    }
    if (pk == bud && s0_prune(t)) { tag(t, 'S'); putv(t, t.pack.size()); for (int d : t.pack) putv(t, d);
        putv(t, t.gsteps.size()); for (auto &st : t.gsteps) { putv(t, st.first); putv(t, st.second); } putv(t, t.gtd); return; }
    if (QUOTQ && bud - pk <= 2 && bud - pk >= 0) { std::vector<std::pair<int, u64>> qh;
        if (fpq_cut(t, bud - pk, QHINT ? &qh : nullptr)) { tag(t, 'Q'); putv(t, t.pack.size()); for (int d : t.pack) putv(t, d);
            if (QHINT) { putv(t, qh.size()); for (auto &pr : qh) { putv(t, pr.first); putv(t, pr.second); } } return; } }
    if (t.mode != 1 && (int)t.chosen.size() == t.gen_depth) {
        t.cuts->push_back({t.itroot, t.chosen, t.sibex, t.qfrom});
        if (t.mode == 0) tag(t, 'X');
        else { t.segs->back().sub = (long long)t.cuts->size() - 1; t.segs->push_back(Seg()); t.nodes--; t.ncut++; }  // node counted by the sub-item
        return;
    }
    int best = -1, bc = 1 << 30;
    for (int w = 0; w < NW; w++) { u64 x = t.S[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; int d = w * 64 + b; if (t.cnt[d] < bc) { bc = t.cnt[d]; best = d; } } }
    if (bc == 0) { tag(t, 'K'); putv(t, best); return; }
    vector<int> br; for (int c : dcol[best]) if (t.st[c] == 0) br.push_back(c);
    tag(t, 'B'); putv(t, best);
    vector<int> ex;
    for (int c : br) {
        excl(t, c); t.st[c] = 1; t.chosen.push_back(c); flip(t, c);
        int qx[2], nq = 0;
        if (QEXCL) for (int k = 0; k < 3; k++) { int o = (c / 3) * 3 + k; if (o != c && t.st[o] == 0) { excl(t, o); qx[nq++] = o; } }
        hdfs(t);
        for (int j = 0; j < nq; j++) unexcl(t, qx[j]);
        flip(t, c); t.chosen.pop_back();
        t.st[c] = 2; ex.push_back(c); t.sibex.push_back(c);
    }
    for (int c : ex) { unexcl(t, c); t.sibex.pop_back(); }
}
vector<int> roots;
static void hinit(HThr &t) { t.dmark.assign(nd, 0); t.dvars.resize(nd); t.st.assign(nc, 0); t.cnt.assign(nd, 0); t.S.assign(NW, 0); t.used_mark.assign(nc, 0); }
// root state (e1q setup; ROOTQ also drops the root's qubit group)
static void setup_root(HThr &t, int r) {
    for (int c = 0; c < nc; c++) t.st[c] = (ordk[c] >= ordk[r] && c != r && !(ROOTQ && c / 3 == r / 3)) ? 0 : 2;
    for (int d = 0; d < nd; d++) { int k = 0; for (int c : dcol[d]) k += t.st[c] == 0; t.cnt[d] = k; }
    fill(t.S.begin(), t.S.end(), 0); t.chosen.assign(1, r); t.sibex.clear(); flip(t, r);
}
// item state (e1q task setup; TASKQ also re-hides the qubit-mates of chosen[1..])
static void setup_item(HThr &t, const Item &it) {
    setup_root(t, it.chosen[0]);
    for (int c : it.sibex) { excl(t, c); t.sibex.push_back(c); }
    for (size_t q = 1; q < it.chosen.size(); q++) { int c = it.chosen[q]; excl(t, c); t.st[c] = 1; t.chosen.push_back(c); flip(t, c); }
    t.qfrom = it.qfrom;
    if (QEXCL) for (size_t q = it.qfrom; q < it.chosen.size(); q++) { int c = it.chosen[q]; for (int k = 0; k < 3; k++) { int o = (c / 3) * 3 + k; if (t.st[o] == 0) excl(t, o); } }
}

// ============================================================================================================
// DEVICE
// ============================================================================================================
__constant__ int d_nd, d_nc, d_W, d_qexcl, d_rootq, d_taskq;
struct Dev { const short *cdet; const unsigned char *ccnt; const short *dcol; const unsigned char *dcnt; const u64 *cobs; const int *ordk; };
__device__ __forceinline__ bool isfree(const u64 *F, int c) { return (F[c >> 6] >> (c & 63)) & 1ULL; }
__device__ __forceinline__ void putd(unsigned char *o, unsigned long long &p, unsigned long long x) { while (x >= 128) { o[p++] = (unsigned char)(x | 128); x >>= 7; } o[p++] = (unsigned char)x; }

// res[i] = {status, nodes, offset, length}: status 1 done, 2 suspended (prefix + path block), 3 find (CPU rerun),
// 0 not taken (arena near full), 5 root-level suspension (CPU)
struct Res { int status; int pad; unsigned long long nodes, off, len; };

#include "code_gpu_warp.cuh"

// ============================================================================================================
// HOST: inputs, GPU context, suspension parsing (shared by the batch driver below and by g1serve.cu)
// ============================================================================================================
static long long envll(const char *k, long long dflt) { const char *v = getenv(k); return v ? atoll(v) : dflt; }

static int load_inputs(const char *code, const char *perms) {
    QEXCL = getenv("QEXCL") != nullptr; ROOTQ = getenv("ROOTQ") != nullptr; TASKQ = getenv("TASKQ") != nullptr;
    if (getenv("QGROUP3")) QEXCL = ROOTQ = TASKQ = true;   // pkg e1q semantics (ExecQ kids1q / rootSt1q)
    EXACT = getenv("EXACT") != nullptr; if (getenv("EXACT_STEPS")) EXACT_STEPS = atoll(getenv("EXACT_STEPS"));
    bool oldfmt = getenv("G1_OLDFMT") != nullptr;   // calib-era code.txt (one hex logical mask per column)
    QUOTQ = getenv("QUOT") != nullptr; QHINT = getenv("QHINT") != nullptr;
    MIS = getenv("MIS") != nullptr; MISSLACK = getenv("MISSLACK") ? atoi(getenv("MISSLACK")) : 0;
    FILE *f = fopen(code, "r");
    if (!f || fscanf(f, "%d %d %d", &nd, &no, &nc) != 3) return 2;
    if (oldfmt && no > 64) return 3;
    LW = (no + 63) / 64; if (LW < 1) LW = 1;
    if (LW > LWMAX) { fprintf(stderr, "FATAL: LWMAX\n"); return 3; }
    if (nc > 64 * CW || nd > 64 * DW || W > WMAX) { fprintf(stderr, "FATAL: size limits nc %d nd %d W %d\n", nc, nd, W); return 3; }
    cdet.resize(nc); cobs.assign(nc, vector<u64>(LW, 0)); dcol.resize(nd);
    for (int c = 0; c < nc; c++) {
        int w; if (fscanf(f, "%d", &w) != 1) return 2; cdet[c].resize(w);
        for (int i = 0; i < w; i++) { if (fscanf(f, "%d", &cdet[c][i]) != 1) return 2; dcol[cdet[c][i]].push_back(c); }
        if (oldfmt) { unsigned long long o; long long k; if (fscanf(f, "%llx %lld", &o, &k) != 2) return 2; cobs[c][0] = o; }
        else { int k; if (fscanf(f, "%d", &k) != 1) return 2;
            for (int i = 0; i < k; i++) { int j; if (fscanf(f, "%d", &j) != 1 || j < 0 || j >= no) return 2; cobs[c][j >> 6] |= 1ULL << (j & 63); } }
    }
    fclose(f);
    for (int c = 0; c < nc; c++) if ((int)cdet[c].size() > CDMAX) { fprintf(stderr, "FATAL CDMAX\n"); return 3; }
    for (int d = 0; d < nd; d++) if ((int)dcol[d].size() > DDMAX) { fprintf(stderr, "FATAL DDMAX\n"); return 3; }
    FILE *g = fopen(perms, "r"); int ng, npc; if (!g || fscanf(g, "%d %d", &ng, &npc) != 2 || npc != nc) return 4;
    G.assign(ng, vector<int>(nc));
    for (auto &p : G) for (auto &x : p) if (fscanf(g, "%d", &x) != 1) return 4;
    fclose(g);
    ordk.assign(nc, -1);
    for (int c = 0; c < nc; c++) if (ordk[c] < 0) { int id = roots.size(); roots.push_back(c); for (auto &p : G) ordk[p[c]] = id; }
    if (getenv("ORB_ORDER")) { vector<int> rk; if (!parse_orb_order(getenv("ORB_ORDER"), (int)roots.size(), rk)) return 7; for (int c = 0; c < nc; c++) ordk[c] = rk[ordk[c]];
        vector<int> nr(roots.size()); for (size_t j = 0; j < roots.size(); j++) nr[rk[j]] = roots[j]; roots = nr; }
    NW = (nd + 63) / 64;
    return 0;
}
// prepass of root i (e1q, gen depth = split): its tasks, in prepass order; optionally write the TL1P file
static long long prepass_root(HThr &h, size_t i, int split, vector<Item> &tk, const char *predir) {
    vector<Seg> sg(1); tk.clear();
    if (split <= 1) { tk.push_back({(int)i, {roots[i]}, {}, 1}); return 0; }
    setup_root(h, roots[i]); h.qfrom = TASKQ ? 1 : split; h.mode = 0; h.gen_depth = split; h.cuts = &tk; h.segs = &sg; h.itroot = i; long long n0 = h.nodes;
    hdfs(h);
    if (predir) { char fn[4096]; snprintf(fn, sizeof fn, "%s/l1_pre_root%03zu.bin", predir, i); FILE *tf = fopen(fn, "wb");
        vector<uint8_t> hd = {'T', 'L', '1', 'P'}; put(hd, i);
        if (!tf || fwrite(hd.data(), 1, hd.size(), tf) != hd.size() || fwrite(sg[0].b.data(), 1, sg[0].b.size(), tf) != sg[0].b.size() || fclose(tf)) { fprintf(stderr, "FATAL prepass write\n"); exit(21); } }
    return h.nodes - n0;
}
static vector<uint8_t> task_header(const Item &it) {
    vector<uint8_t> v = {'T', 'L', '1', 'B'}; put(v, it.root); put(v, it.chosen.size()); for (int c : it.chosen) put(v, c); put(v, it.sibex.size()); for (int c : it.sibex) put(v, c);
    return v;
}
// suspended item: sub-items in stream order (first = the current node, then for l = lev-1 .. 0 the untried children)
static void parse_susp(const Item &base, const unsigned char *b, const Res &r, vector<Item> &subs) {
    size_t q = r.len;
    auto rd = [&]() { unsigned long long x = 0; int sh = 0; while (true) { unsigned char c = b[q++]; x |= (unsigned long long)(c & 127) << sh; sh += 7; if (c < 128) return x; } };
    int lev = rd(); vector<int> kc(lev), ic(lev); vector<vector<int>> cd(lev);
    for (int l = 0; l < lev; l++) { kc[l] = rd(); ic[l] = rd(); cd[l].resize(kc[l]); for (int j = 0; j < kc[l]; j++) cd[l][j] = rd(); }
    if (lev < 1 || q != r.len + (size_t)r.pad) { fprintf(stderr, "FATAL suspension block\n"); exit(30); }
    auto mk = [&](int L, int j) {   // child cand[L][j] of the path node at level L
        Item x; x.root = base.root; x.qfrom = base.qfrom; x.chosen = base.chosen; x.sibex = base.sibex;
        for (int l = 0; l < L; l++) { x.chosen.push_back(cd[l][ic[l] - 1]); for (int t = 0; t < ic[l] - 1; t++) x.sibex.push_back(cd[l][t]); }
        x.chosen.push_back(cd[L][j]); for (int t = 0; t < j; t++) x.sibex.push_back(cd[L][t]);
        subs.push_back(x); };
    subs.clear(); mk(lev - 1, ic[lev - 1] - 1);
    for (int l = lev - 1; l >= 0; l--) for (int j = ic[l]; j < kc[l]; j++) mk(l, j);
}
struct GpuCtx {
    DevW DWv; bool warp = true; int blocks = 0, threads = 0, wpb = 4; size_t smem = 0, nthr = 0;
    unsigned long long cap = 0, budget = 0, acap = 0;
    unsigned char *dscr = nullptr, *darena = nullptr; XS *dxs = nullptr; unsigned long long *dnext = nullptr, *dapos = nullptr;
    vector<unsigned char> harena; double ksec_total = 0;
    int *denc = nullptr; long long *doff = nullptr; Res *dres = nullptr; size_t enc_cap = 0, n_cap = 0;   // grow-only
    int init() {
        int dev = envll("G1_GPU", 0); CK(cudaSetDevice(dev));
        if (envll("G1_BLOCKSYNC", 0)) CK(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));   // sleep, don't spin, while waiting
        blocks = envll("G1_BLOCKS", 468); threads = envll("G1_THREADS", 64);
        cap = envll("G1_CAP", 1 << 20); budget = envll("G1_BUDGET", 20000); acap = envll("G1_ARENA", 8LL << 30);
        int a = nd, b = nc, w = W, qx = QEXCL, rq = ROOTQ, tq = TASKQ;
        CK(cudaMemcpyToSymbol(d_nd, &a, sizeof a)); CK(cudaMemcpyToSymbol(d_nc, &b, sizeof b)); CK(cudaMemcpyToSymbol(d_W, &w, sizeof w));
        CK(cudaMemcpyToSymbol(d_qexcl, &qx, sizeof qx)); CK(cudaMemcpyToSymbol(d_rootq, &rq, sizeof rq)); CK(cudaMemcpyToSymbol(d_taskq, &tq, sizeof tq));
        { int lw = LW, ex = EXACT, mi = MIS, ms = MISSLACK, qu = QUOTQ, qhh = QHINT; long long es = EXACT_STEPS; CK(cudaMemcpyToSymbol(d_quot, &qu, sizeof qu)); CK(cudaMemcpyToSymbol(d_qhint, &qhh, sizeof qhh));
          CK(cudaMemcpyToSymbol(d_LW, &lw, sizeof lw)); CK(cudaMemcpyToSymbol(d_exact, &ex, sizeof ex)); CK(cudaMemcpyToSymbol(d_mis, &mi, sizeof mi));
          CK(cudaMemcpyToSymbol(d_misslack, &ms, sizeof ms)); CK(cudaMemcpyToSymbol(d_exact_steps, &es, sizeof es)); }
        vector<short> hcd(nc * CDMAX, 0), hdc(nd * DDMAX, 0); vector<unsigned char> hcc(nc), hdn(nd);
        for (int c = 0; c < nc; c++) { hcc[c] = cdet[c].size(); for (size_t k = 0; k < cdet[c].size(); k++) hcd[c * CDMAX + k] = cdet[c][k]; }
        for (int d = 0; d < nd; d++) { hdn[d] = dcol[d].size(); for (size_t k = 0; k < dcol[d].size(); k++) hdc[d * DDMAX + k] = dcol[d][k]; }
        short *p1, *p3; unsigned char *p2, *p4; u64 *p5; int *p6; u64 *p7;
        CK(cudaMalloc(&p1, hcd.size() * 2)); CK(cudaMemcpy(p1, hcd.data(), hcd.size() * 2, cudaMemcpyHostToDevice));
        CK(cudaMalloc(&p2, nc)); CK(cudaMemcpy(p2, hcc.data(), nc, cudaMemcpyHostToDevice));
        CK(cudaMalloc(&p3, hdc.size() * 2)); CK(cudaMemcpy(p3, hdc.data(), hdc.size() * 2, cudaMemcpyHostToDevice));
        CK(cudaMalloc(&p4, nd)); CK(cudaMemcpy(p4, hdn.data(), nd, cudaMemcpyHostToDevice));
        vector<u64> hob((size_t)nc * LW); for (int c = 0; c < nc; c++) for (int w = 0; w < LW; w++) hob[(size_t)c * LW + w] = cobs[c][w];
        CK(cudaMalloc(&p5, hob.size() * 8)); CK(cudaMemcpy(p5, hob.data(), hob.size() * 8, cudaMemcpyHostToDevice));
        CK(cudaMalloc(&p6, nc * 4)); CK(cudaMemcpy(p6, ordk.data(), nc * 4, cudaMemcpyHostToDevice));
        vector<u64> hcb((size_t)nc * DW, 0); for (int c = 0; c < nc; c++) for (int d : cdet[c]) hcb[(size_t)c * DW + (d >> 6)] |= 1ULL << (d & 63);
        CK(cudaMalloc(&p7, hcb.size() * 8)); CK(cudaMemcpy(p7, hcb.data(), hcb.size() * 8, cudaMemcpyHostToDevice));
        DWv.cdet = p1; DWv.ccnt = p2; DWv.dcol = p3; DWv.dcnt = p4; DWv.cobs = p5; DWv.ordk = p6; DWv.colbits = p7;
        warp = true; wpb = envll("G1_WPB", 4);
        smem = (size_t)wpb * sizeof(WS);
        if (warp) { threads = 32 * wpb; CK(cudaFuncSetAttribute(kernw, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)smem)); }
        nthr = warp ? (size_t)blocks * wpb : (size_t)blocks * threads;
        fprintf(stderr, "kernel %s blocks %d threads %d smem/block %zu (WS %zu) budget %llu cap %llu arena %llu\n", warp ? "warp" : "thread", blocks, threads, warp ? smem : 0, sizeof(WS), budget, cap, acap);
        if (acap < 2 * nthr * cap) { fprintf(stderr, "FATAL: G1_ARENA must be >= 2 * warps * G1_CAP (%zu)\n", 2 * nthr * (size_t)cap); return 9; }
        CK(cudaMalloc(&dscr, nthr * cap)); CK(cudaMalloc(&dxs, nthr * sizeof(XS))); CK(cudaMalloc(&darena, acap)); CK(cudaMalloc(&dnext, 8)); CK(cudaMalloc(&dapos, 8));
        return 0;
    }
    // ---- double-buffered rounds (g1serve): up to 2 launches in flight, each with its own device buffers, stream and
    // host arena. Output bytes per item are independent of which slot / launch ran it (same kernel, same item).
    struct Slot {
        cudaStream_t st = nullptr; unsigned char *dscr = nullptr, *darena = nullptr; XS *dxs = nullptr;
        unsigned long long *dnext = nullptr, *dapos = nullptr; int *denc = nullptr; long long *doff = nullptr; Res *dres = nullptr;
        size_t enc_cap = 0, n_cap = 0, n = 0; bool busy = false;
        unsigned char *harena = nullptr; unsigned long long used = 0; vector<Res> hres; vector<long long> ids;
        std::chrono::steady_clock::time_point t_launch;
    };
    Slot sl[2]; int nslot = 1; double t_prep = 0, t_wait = 0, t_d2h = 0;
    int init_slots(int k) {
        nslot = k;
        for (int i = 0; i < k; i++) { Slot &s = sl[i];
            CK(cudaStreamCreateWithFlags(&s.st, cudaStreamNonBlocking));
            if (i == 0) { s.dscr = dscr; s.dxs = dxs; s.darena = darena; s.dnext = dnext; s.dapos = dapos; }
            else { CK(cudaMalloc(&s.dscr, nthr * cap)); CK(cudaMalloc(&s.dxs, nthr * sizeof(XS))); CK(cudaMalloc(&s.darena, acap)); CK(cudaMalloc(&s.dnext, 8)); CK(cudaMalloc(&s.dapos, 8)); }
            if (envll("G1_PINNED", 1)) CK(cudaHostAlloc((void **)&s.harena, acap, cudaHostAllocDefault));   // pinned: fast D2H
            else s.harena = (unsigned char *)malloc(acap);   // no zero-fill
        }
        return 0;
    }
    void launch_async(Slot &s, const vector<const Item *> &its) {
        auto t0 = chrono::steady_clock::now();
        vector<int> enc; vector<long long> off;
        for (const Item *it : its) { off.push_back(enc.size()); enc.push_back(it->qfrom); enc.push_back(it->chosen.size()); for (int c : it->chosen) enc.push_back(c); enc.push_back(it->sibex.size()); for (int c : it->sibex) enc.push_back(c); }
        size_t n = its.size(); s.n = n;
        if (enc.size() + 1 > s.enc_cap) { if (s.denc) CK(cudaFree(s.denc)); s.enc_cap = 2 * (enc.size() + 1); CK(cudaMalloc(&s.denc, s.enc_cap * 4)); }
        if (n + 1 > s.n_cap) { if (s.doff) { CK(cudaFree(s.doff)); CK(cudaFree(s.dres)); } s.n_cap = 2 * (n + 1); CK(cudaMalloc(&s.doff, s.n_cap * 8)); CK(cudaMalloc(&s.dres, s.n_cap * sizeof(Res))); }
        CK(cudaMemcpyAsync(s.denc, enc.data(), enc.size() * 4, cudaMemcpyHostToDevice, s.st));
        CK(cudaMemcpyAsync(s.doff, off.data(), n * 8, cudaMemcpyHostToDevice, s.st));
        CK(cudaMemsetAsync(s.dres, 0, n * sizeof(Res), s.st));
        CK(cudaMemsetAsync(s.dnext, 0, 8, s.st)); CK(cudaMemsetAsync(s.dapos, 0, 8, s.st));
        kernw<<<blocks, threads, smem, s.st>>>(DWv, s.denc, s.doff, (long long)n, s.dnext, s.dscr, cap, budget, s.darena, s.dapos, acap, s.dres, acap > nthr * cap ? acap - nthr * cap : 0, s.dxs);
        CK(cudaGetLastError());
        s.busy = true; s.t_launch = chrono::steady_clock::now();
        t_prep += chrono::duration<double>(s.t_launch - t0).count();
    }
    // wait for slot s, copy its results to the host (hres, harena)
    void finish(Slot &s) {
        auto t0 = chrono::steady_clock::now();
        CK(cudaStreamSynchronize(s.st));
        auto t1 = chrono::steady_clock::now(); t_wait += chrono::duration<double>(t1 - t0).count();
        ksec_total += chrono::duration<double>(t1 - s.t_launch).count();
        s.hres.resize(s.n); CK(cudaMemcpy(s.hres.data(), s.dres, s.n * sizeof(Res), cudaMemcpyDeviceToHost));
        CK(cudaMemcpy(&s.used, s.dapos, 8, cudaMemcpyDeviceToHost)); s.used = min(s.used, acap);
        CK(cudaMemcpy(s.harena, s.darena, s.used, cudaMemcpyDeviceToHost));
        s.busy = false; t_d2h += chrono::duration<double>(chrono::steady_clock::now() - t1).count();
    }
    // one launch over the given items; results in hres, their bytes in harena
    double launch(const vector<const Item *> &its, vector<Res> &hres) {
        vector<int> enc; vector<long long> off;
        for (const Item *it : its) { off.push_back(enc.size()); enc.push_back(it->qfrom); enc.push_back(it->chosen.size()); for (int c : it->chosen) enc.push_back(c); enc.push_back(it->sibex.size()); for (int c : it->sibex) enc.push_back(c); }
        size_t n = its.size();
        if (enc.size() + 1 > enc_cap) { if (denc) CK(cudaFree(denc)); enc_cap = 2 * (enc.size() + 1); CK(cudaMalloc(&denc, enc_cap * 4)); }
        if (n + 1 > n_cap) { if (doff) { CK(cudaFree(doff)); CK(cudaFree(dres)); } n_cap = 2 * (n + 1); CK(cudaMalloc(&doff, n_cap * 8)); CK(cudaMalloc(&dres, n_cap * sizeof(Res))); }
        CK(cudaMemcpy(denc, enc.data(), enc.size() * 4, cudaMemcpyHostToDevice));
        CK(cudaMemcpy(doff, off.data(), n * 8, cudaMemcpyHostToDevice));
        CK(cudaMemset(dres, 0, n * sizeof(Res)));
        CK(cudaMemset(dnext, 0, 8)); CK(cudaMemset(dapos, 0, 8));
        auto g0 = chrono::steady_clock::now();
        if (warp) kernw<<<blocks, threads, smem>>>(DWv, denc, doff, (long long)n, dnext, dscr, cap, budget, darena, dapos, acap, dres, acap > nthr * cap ? acap - nthr * cap : 0, dxs);
        CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
        double ksec = chrono::duration<double>(chrono::steady_clock::now() - g0).count(); ksec_total += ksec;
        hres.resize(n); CK(cudaMemcpy(hres.data(), dres, n * sizeof(Res), cudaMemcpyDeviceToHost));
        unsigned long long used; CK(cudaMemcpy(&used, dapos, 8, cudaMemcpyDeviceToHost)); used = min(used, acap);
        harena.resize(used); CK(cudaMemcpy(harena.data(), darena, used, cudaMemcpyDeviceToHost));
        return ksec;
    }
};

#ifndef G1_NO_MAIN
// ============================================================================================================
// HOST batch driver
// ============================================================================================================
int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage: g1q code.txt perms.txt W split outfile.frames [root|-1] [from] [to]\n"); return 1; }
    W = atoi(argv[3]); int split = atoi(argv[4]);
    if (int e = load_inputs(argv[1], argv[2])) return e;
    long long selroot = argc > 6 ? atoll(argv[6]) : -1, sfrom = argc > 7 ? atoll(argv[7]) : 0, sto = argc > 8 ? atoll(argv[8]) : (1LL << 60);
    auto t0 = chrono::steady_clock::now();
    // ---- prepass (e1q, gen depth = split) -> tasks
    vector<Item> items; vector<int> item_task_root; vector<long long> item_loc;
    HThr h; hinit(h);
    long long cpu_nodes = 0;
    for (size_t i = 0; i < roots.size(); i++) {
        if (selroot >= 0 && (long long)i != selroot) continue;
        vector<Item> tk; cpu_nodes += prepass_root(h, i, split, tk, getenv("G1_PREPASS"));
        for (size_t q = 0; q < tk.size(); q++) if ((long long)q >= sfrom && (long long)q < sto) { items.push_back(tk[q]); item_task_root.push_back(i); item_loc.push_back(q); }
    }
    long long ntask = items.size();
    fprintf(stderr, "roots %zu tasks(selected) %lld prepass nodes %lld\n", roots.size(), ntask, cpu_nodes);
    // per item: segments (when suspended / re-split) or bytes (when finished)
    vector<vector<Seg>> isegs(items.size()); vector<vector<uint8_t>> ibytes(items.size()); vector<int> idone(items.size(), 0);
    vector<long long> inodes(items.size(), 0);
    bool cpuonly = getenv("G1_CPUONLY") != nullptr;
    long long delta = envll("G1_DELTA", 2);
    auto newitem = [&](const Item &x) { items.push_back(x); isegs.emplace_back(); ibytes.emplace_back(); idone.push_back(0); inodes.push_back(0); return (long long)items.size() - 1; };
    auto run_cpu_full = [&](long long id) {
        Item it = items[id]; HThr &t = h; setup_item(t, it); vector<Seg> sg(1); vector<Item> dummy; t.mode = 1; t.segs = &sg; t.cuts = &dummy; long long n0 = t.nodes;
        hdfs(t); inodes[id] = t.nodes - n0; ibytes[id] = sg[0].b; idone[id] = 1;
    };
    auto resplit = [&](long long id, vector<long long> &nxt) {   // CPU re-split (v1 kernel only)
        Item it = items[id]; HThr &t = h; setup_item(t, it); vector<Seg> sg(1); vector<Item> sub; t.mode = 2; t.segs = &sg; t.cuts = &sub;
        t.gen_depth = (int)it.chosen.size() + delta; t.itroot = it.root; long long n0 = t.nodes;
        hdfs(t); inodes[id] = t.nodes - n0;
        long long base = items.size();
        for (auto &s : sg) if (s.sub >= 0) s.sub += base;
        isegs[id] = sg; idone[id] = 2;
        for (auto &x : sub) nxt.push_back(newitem(x));
    };
    long long gpu_nodes = 0, resplits = 0, cpufull = 0, gpu_bytes = 0;
    bool noout = getenv("G1_NOOUT") != nullptr;   // count only: GPU bytes are discarded (no frames written)
    GpuCtx gx;
    if (cpuonly) { for (long long id = 0; id < ntask; id++) run_cpu_full(id); }
    else {
        if (int e = gx.init()) return e;
        vector<long long> pending; for (long long id = 0; id < ntask; id++) pending.push_back(id);
        int round = 0; vector<Res> hres; vector<Item> subs;
        while (!pending.empty()) {
            vector<const Item *> its; for (long long id : pending) its.push_back(&items[id]);
            double ksec = gx.launch(its, hres);
            vector<long long> nxt; long long nd1 = 0, nr = 0, nf = 0, na = 0;
            for (size_t q = 0; q < pending.size(); q++) {
                long long id = pending[q]; Res r = hres[q];
                const unsigned char *b = gx.harena.data() + r.off;
                if (r.status == 1) { if (!noout) ibytes[id].assign(b, b + r.len); else gpu_bytes += r.len; inodes[id] = r.nodes; idone[id] = 1; gpu_nodes += r.nodes; nd1++; }
                else if (r.status == 2 && gx.warp) {   // suspended: prefix + sub-items from the path block
                    Item base = items[id]; parse_susp(base, b, r, subs);
                    vector<Seg> sg(1); if (!noout) sg[0].b.assign(b, b + r.len); else gpu_bytes += r.len;
                    sg[0].sub = newitem(subs[0]); nxt.push_back(sg[0].sub);
                    for (size_t k = 1; k < subs.size(); k++) { Seg e; e.sub = newitem(subs[k]); nxt.push_back(e.sub); sg.push_back(e); }
                    isegs[id] = sg; idone[id] = 2; inodes[id] = r.nodes; gpu_nodes += r.nodes; resplits++; nr++;
                }
                else if (r.status == 2 || r.status == 5) { resplit(id, nxt); resplits++; nr++; }
                else if (r.status == 3) { run_cpu_full(id); cpufull++; nf++; }
                else { nxt.push_back(id); na++; }  // 0 = not taken (arena near full), 4 = arena full (v1 kernel)
            }
            fprintf(stderr, "round %d items %zu done %lld resplit %lld find %lld retry %lld arena %.1f MB kernel %.2f s\n", round, pending.size(), nd1, nr, nf, na, gx.harena.size() / 1e6, ksec);
            pending = nxt; round++;
        }
    }
    double gpu_sec = gx.ksec_total;
    if (noout) {
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        fprintf(stderr, "SUMMARY(NOOUT) W=%d tasks %lld gpu_nodes %lld gpu_bytes %lld (%.2f B/node, record bytes only) gpu_sec %.2f (%.3g nodes/s) suspensions %lld cpufull %lld wall %.2f\n",
                W, ntask, gpu_nodes, gpu_bytes, (double)gpu_bytes / max(1LL, gpu_nodes), gpu_sec, gpu_nodes / max(1e-9, gpu_sec), resplits, cpufull, sec);
        return cpufull ? 10 : 0;
    }
    // ---- assemble frames in task order
    FILE *o = fopen(argv[5], "wb"); if (!o) return 20;
    long long tot_nodes = 0, tot_bytes = 0;
    function<void(long long, vector<uint8_t> &, long long &)> emit = [&](long long id, vector<uint8_t> &v, long long &nn) {
        nn += inodes[id];
        if (idone[id] == 1) { v.insert(v.end(), ibytes[id].begin(), ibytes[id].end()); return; }
        for (auto &s : isegs[id]) { v.insert(v.end(), s.b.begin(), s.b.end()); if (s.sub >= 0) emit(s.sub, v, nn); }
    };
    for (long long id = 0; id < ntask; id++) {
        vector<uint8_t> v = task_header(items[id]);
        long long nn = 0; emit(id, v, nn);
        uint64_t n = v.size(); unsigned char hb[8]; for (int i = 0; i < 8; i++) hb[i] = (unsigned char)(n >> (8 * i));
        if (fwrite(hb, 1, 8, o) != 8 || fwrite(v.data(), 1, n, o) != n) return 21;
        fprintf(stderr, "task %d %lld nodes %lld bytes %zu\n", item_task_root[id], item_loc[id], nn, v.size());
        tot_nodes += nn; tot_bytes += n;
    }
    if (fclose(o) != 0) return 22;
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    fprintf(stderr, "SUMMARY W=%d tasks %lld task_nodes %lld bytes %lld (%.2f B/node) gpu_nodes %lld gpu_sec %.2f (%.3g nodes/s) resplits %lld cpufull %lld wall %.2f\n",
            W, ntask, tot_nodes, tot_bytes, (double)tot_bytes / max(1LL, tot_nodes), gpu_nodes, gpu_sec, gpu_nodes / max(1e-9, gpu_sec), resplits, cpufull, sec);
    return 0;
}
#endif
