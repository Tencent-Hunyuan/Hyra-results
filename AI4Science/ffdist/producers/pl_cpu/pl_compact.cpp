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
// e1tr4 = e1tr3 + streaming (two-gross rerun; nothing about the search changes):
// E1_COUNT=1 print the per-root task counts after the prepasses, as JSON on stdout, and exit
// E1_PREPASS=DIR (with E1_COUNT) also write each root's prepass trace to DIR/l1_pre_rootIII.bin;
// these files are frozen inputs: one prepass per root for all of its units
// E1_STREAM=1 E1_ROOT=i E1_FROM=a E1_TO=b (threads must be 1) write to stdout, as frames (u64 little-endian
// length, then the bytes): the traces of root i's tasks a..b-1 (local index, prepass order), and nothing else
// (the prepass is NOT streamed: the checker reads the frozen prepass file); the skeleton file holds this unit's finds; the summary goes to stderr.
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
#include "packing_kernel.hpp"
#include <cerrno>
#include <climits>
#ifdef QUOT
#include "quotient_local.hpp"
packing_quotient_local::Index *QIDX = nullptr;
#endif
using namespace std;
typedef uint64_t u64;

int nd, no, nc, W, NW; long long TAGS[128];
vector<vector<int>> cdet, dcol;
vector<u64> cobs;
vector<vector<int>> G;  // permutations of columns
vector<int> ordk;
fp::Kernel *FPK = nullptr;
int FP_MAXREM=9, FP_TRIALS=8, FP_ZOPT=0, FP_GRAPH=0;
long long FP_CALLS=0, FP_P=0, FP_L=0;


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
};
static bool TRACE = false;
static bool STREAM = false; static long long SROOT = -1, SFROM = 0, STO = 0;
static void frame_out(const std::vector<uint8_t> &b) {
    uint64_t n = b.size(); unsigned char h[8]; for (int i = 0; i < 8; i++) h[i] = (unsigned char)(n >> (8 * i));
    if (fwrite(h, 1, 8, stdout) != 8 || fwrite(b.data(), 1, n, stdout) != n || fflush(stdout) != 0) { fprintf(stderr, "FATAL stream write\n"); exit(22); }
}
static inline void put(Thr &t, unsigned long long x) { while (x >= 128) { t.tr.push_back((uint8_t)(x | 128)); x >>= 7; } t.tr.push_back((uint8_t)x); }
static inline void tag(Thr &t, char c) { t.ntag[(int)c]++; if (TRACE) t.tr.push_back((uint8_t)c); }
// Frozen prepass stays varint. Only final TASK records use V3B1 widths.
[[noreturn]] static void unsupported(const char *field) { fprintf(stderr,"FATAL V3B1 unsupported/out-of-range %s\n",field); exit(24); }
static inline void fixed_uint(Thr &t, unsigned long long x, unsigned bytes, const char *field) {
    if (!TRACE) return;
    if (bytes == 1 ? x > 255 : bytes == 2 ? x > 65535 : true) unsupported(field);
    for (unsigned i=0;i<bytes;++i) t.tr.push_back(uint8_t(x>>(8*i)));
}
static inline void task_uint(Thr &t, unsigned long long x, unsigned bytes, const char *field) {
    if (!TRACE) return;
    if (t.gen_depth) put(t,x); else fixed_uint(t,x,bytes,field);
}
static inline void det(Thr &t, unsigned long long d) {
    if(d>=static_cast<unsigned long long>(nd))unsupported("detector");
    task_uint(t,d,nd<=256?1:2,"detector");
}
static inline void count8(Thr &t,unsigned long long n){task_uint(t,n,1,"packing count");}
static inline void count16(Thr &t,unsigned long long n){task_uint(t,n,2,"count");}
static inline void domain_index(Thr &t,unsigned long long i){task_uint(t,i,1,"domain index");}
static inline void group_index(Thr &t,unsigned long long i){if(i>=G.size())unsupported("group index");task_uint(t,i,2,"group index");}
static void task_header(Thr&t,int root,const vector<int>&chosen,const vector<int>&excluded){
    const char *magic="V3B1";t.tr.insert(t.tr.end(),magic,magic+4);
    fixed_uint(t,root,2,"root");fixed_uint(t,chosen.size(),2,"chosen count");
    for(int c:chosen){if(c<0||c>=nc)unsupported("chosen column");fixed_uint(t,c,2,"chosen column");}
    fixed_uint(t,excluded.size(),2,"excluded count");
    for(int c:excluded){if(c<0||c>=nc)unsupported("excluded column");fixed_uint(t,c,2,"excluded column");}
}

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

void dfs(Thr &t) {
    t.nodes++;
    bool empty = true; for (int w = 0; w < NW; w++) if (t.S[w]) { empty = false; break; }
    if (empty) {
        u64 o = 0; for (int c : t.chosen) o ^= cobs[c];
        if (o) { int gi = 0; t.nfind++; t.finds.push_back(canon(t.chosen, &gi)); tag(t, 'E'); group_index(t, gi); } else tag(t, 'Z');
        return;
    }
    int bud = W - (int)t.chosen.size();
    if (bud <= 0) { tag(t, 'W'); return; }
    int pk = lower_bound_pack(t, bud);
    if (pk > bud) {
        if (pk == (1 << 20)) { tag(t, 'K'); det(t, t.zd); }
        else { tag(t, 'P'); count8(t, t.pack.size()); for (int d : t.pack) det(t, d); }
        return;
    }
#ifndef NOS0
    if (pk == bud && s0_prune(t)) { t.s0cuts++; tag(t, 'S'); count8(t, t.pack.size()); for (int d : t.pack) det(t, d);
        count16(t, t.gsteps.size()); for (auto &st : t.gsteps) { det(t, st.first); if(st.second<0||size_t(st.second)>=t.pack.size())unsupported("domain index");domain_index(t, st.second); } det(t, t.gtd); return; }
#endif
#ifdef S1
    if (pk == bud - 1 && pk > 0 && s1_prune(t)) { t.s1cuts++; return; }
#endif
#ifdef QUOT
    if (bud - pk <= 2) { t.qcalls++; auto r = packing_quotient_local::evaluate_packing(*QIDX, t.qws, t.S, t.st, t.pack, bud); if (r.cut) { t.qcuts++; return; } }
#endif
    if (t.gen_depth && (int)t.chosen.size() == t.gen_depth) { t.tasks->push_back({t.chosen, t.sibex}); tag(t, 'X'); return; }
    if (!t.gen_depth && bud >= 2 && bud <= FP_MAXREM) {
        static thread_local vector<uint8_t> fa, fs;
        fa.resize(nc); fs.resize(nd);
        for (int c=0;c<nc;++c) fa[c]=(t.st[c]==0);
        for (int d=0;d<nd;++d) fs[d]=(t.S[d>>6]>>(d&63))&1;
        ++FP_CALLS;
        auto cert=FPK->solve(fa,fs,bud,FP_TRIALS);
        if (cert.tag) {
            if(cert.tag=='L')++FP_L;else ++FP_P;
            tag(t,cert.tag);count8(t,cert.ds.size());for(int d:cert.ds)det(t,d);
            if(cert.tag=='L'){count16(t,cert.z.size());for(int d:cert.z)det(t,d);}
            return;
        }
    }
    int best = -1, bc = 1 << 30;
    for (int w = 0; w < NW; w++) { u64 x = t.S[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; int d = w * 64 + b; if (t.cnt[d] < bc) { bc = t.cnt[d]; best = d; } } }
    if (bc == 0) { tag(t, 'K'); det(t, best); return; }
    vector<int> br; for (int c : dcol[best]) if (t.st[c] == 0) br.push_back(c);
    tag(t, 'B'); det(t, best);
    vector<int> ex;
    for (int c : br) {
        excl(t, c); t.st[c] = 1; t.chosen.push_back(c); flip(t, c);
        dfs(t);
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
    if (!f || fscanf(f, "%d %d %d", &nd, &no, &nc) != 3) return 2;
    if(nd<1||nd>192||no<0||no>64||nc<1||nc>65536||W<0||W>31)unsupported("matrix/W dimensions (producer m<=192,k<=64,n<=65536,W<=31)");
    cdet.resize(nc); cobs.resize(nc); dcol.resize(nd);
    for (int c = 0; c < nc; c++) {
        int w; if (fscanf(f, "%d", &w) != 1 || w<0 || w>nd) return 2; cdet[c].resize(w);
        for (int i = 0; i < w; i++) { if (fscanf(f, "%d", &cdet[c][i]) != 1 || cdet[c][i]<0 || cdet[c][i]>=nd) return 2;for(int j=0;j<i;++j)if(cdet[c][j]==cdet[c][i])return 2;dcol[cdet[c][i]].push_back(c); }
        unsigned long long o; long long k; if (fscanf(f, "%llx %lld", &o, &k) != 2) return 2; if(no<64 && (o>>no))return 2;cobs[c] = o;
    }
    fclose(f);
    FILE *g = fopen(argv[2], "r"); int ng, npc; if (!g || fscanf(g, "%d %d", &ng, &npc) != 2 || npc != nc || ng<1 || ng>65536) return 4;
    G.assign(ng, vector<int>(nc));
    for (auto &p : G) {vector<bool>seen(nc);for (auto &x : p) {if (fscanf(g, "%d", &x) != 1||x<0||x>=nc||seen[x]) return 4;seen[x]=true;}}
    fclose(g);
    // orbits under G (G is a group: closure checked by the prep script); ord = orbit index by min member
    // every permutation must be induced by a row permutation of THIS code (guards against pairing the perms with a
    // different column order of the same code): column c -> p[c] must map detector sets consistently.
    {   vector<int> rowmap(nd);
        for (auto &p : G) {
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
    for (int c = 0; c < nc; c++) if (cdet[c].empty() && cobs[c]) { fprintf(stderr, "weight-1 logical col %d\n", c); }
    if (getenv("ORB_ORDER")) { vector<int> rk; if (!parse_orb_order(getenv("ORB_ORDER"), (int)roots.size(), rk)) { fprintf(stderr, "FATAL: ORB_ORDER must be a permutation of 0..%zu\n", roots.size() - 1); return 7; } for (int c = 0; c < nc; c++) ordk[c] = rk[ordk[c]];
        vector<int> nr(roots.size()); for (size_t j = 0; j < roots.size(); j++) nr[rk[j]] = roots[j]; roots = nr; }
    NW = (nd + 63) / 64;
    if(nthr!=1){fprintf(stderr,"FP scratch producer requires threads=1\n");return 23;}
    if(getenv("FP_MAXREM"))FP_MAXREM=atoi(getenv("FP_MAXREM"));
    if(getenv("FP_TRIALS"))FP_TRIALS=atoi(getenv("FP_TRIALS"));
    if(getenv("FP_ZOPT"))FP_ZOPT=atoi(getenv("FP_ZOPT"));
    if(getenv("FP_GRAPH"))FP_GRAPH=atoi(getenv("FP_GRAPH"));
    if(FP_MAXREM<0||FP_MAXREM>31||FP_TRIALS<1||FP_TRIALS>65535||FP_ZOPT<0||FP_ZOPT>2||FP_GRAPH<0||FP_GRAPH>1)unsupported("FP options");
    FPK=new fp::Kernel(nd,nc,cdet,dcol);FPK->zopt=FP_ZOPT;FPK->graph_mode=FP_GRAPH;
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
    if(getenv("TRACE"))unsupported("TRACE directory mode; use E1_STREAM for V3B1 tasks");
    TRACE = getenv("TRACE") != nullptr;
    STREAM = getenv("E1_STREAM") != nullptr;
    if (getenv("E1_PREPASS")) {
        if (!getenv("E1_COUNT") || TRACE) { fprintf(stderr, "FATAL: E1_PREPASS needs E1_COUNT and no TRACE dir\n"); return 9; }
        TRACE = true;
    }
    if (STREAM) {
        if (!getenv("E1_ROOT") || !getenv("E1_FROM") || !getenv("E1_TO") || nthr != 1 || TRACE || getenv("E1_TASKMOD")) { fprintf(stderr, "FATAL: E1_STREAM needs E1_ROOT, E1_FROM, E1_TO, threads 1, no TRACE dir, no sampling\n"); return 9; }
        SROOT = atoll(getenv("E1_ROOT")); SFROM = atoll(getenv("E1_FROM")); STO = atoll(getenv("E1_TO"));if(SROOT<0||SROOT>=(long long)roots.size()||SFROM<0||STO<SFROM)unsupported("stream range");TRACE = true;
    }
    int split = getenv("E1_SPLIT") ? atoi(getenv("E1_SPLIT")) : 0;
    if(split<2||split>W)unsupported("E1_SPLIT must be 2..W");
    vector<pair<vector<int>, vector<int>>> tasks; vector<int> task_root;
    vector<vector<int>> allf; long long nfind = 0, nodes = 0;
    auto t0 = chrono::steady_clock::now();
    omp_set_num_threads(nthr);
    long long s0c = 0, s1c = 0, s1s = 0, s1cd = 0, qc = 0, qk = 0;
#pragma omp parallel reduction(+ : nfind, nodes, s0c, s1c, s1s, s1cd, qc, qk)
    {
        Thr t; t.dsmark.assign(nd, 0); t.dstat.assign(nd, 0); t.cmark.assign(nc, 0); t.dmark.assign(nd, 0); t.dvars.resize(nd); t.st.assign(nc, 0); t.cnt.assign(nd, 0); t.S.assign(NW, 0); t.used_mark.assign(nc, 0);
        auto setup = [&](int r) {
            for (int c = 0; c < nc; c++) t.st[c] = (ordk[c] >= ordk[r] && c != r) ? 0 : 2;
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
                    else if (STREAM) { /* the prepass is a frozen file, not streamed */ }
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
            long long nodes_before = t.nodes;
            setup(roots[task_root[ti]]);
            for (int c : tasks[ti].second) excl(t, c);
            for (size_t q = 1; q < tasks[ti].first.size(); q++) { int c = tasks[ti].first[q]; excl(t, c); t.st[c] = 1; t.chosen.push_back(c); flip(t, c); }
            t.tr.clear(); if (TRACE) { task_header(t,task_root[ti],tasks[ti].first,tasks[ti].second); }
            dfs(t);
            if (STREAM) { frame_out(t.tr); fprintf(stderr, "task %d %lld nodes %lld bytes %zu\n", task_root[ti], loc_of[ti], t.nodes - nodes_before, t.tr.size()); }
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
        write_level1_manifest(argv[5], argv[1], argv[2], W, nodes, allf.size(), tm == 1 && !STREAM, std::string("e1s0_inline_V3B1") + (getenv("ORB_ORDER") ? std::string(" ORB_ORDER=") + getenv("ORB_ORDER") : std::string(""))); }
    FILE *so = STREAM ? stderr : stdout;
    fprintf(so, "W=%d nodes %lld finds %lld distinct_orbits %zu sec %.2f byweight", W, nodes, nfind, allf.size(), sec);
    for (int w = 1; w <= W; w++) if (byw[w]) fprintf(so, " %d:%lld", w, byw[w]);
    fprintf(so, " s0cuts %lld s1cuts %lld s1_noF %lld s1cand %lld qcalls %lld qcuts %lld\n", s0c, s1c, s1s, s1cd, qc, qk);
    fprintf(so, "FP maxrem=%d trials=%d zopt=%d graph=%d calls=%lld P=%lld L=%lld mis_visits=%zu\n",FP_MAXREM,FP_TRIALS,FP_ZOPT,FP_GRAPH,FP_CALLS,FP_P,FP_L,FPK->totalvisits);
    fprintf(so, "TAGS"); for (int q = 0; q < 128; q++) if (TAGS[q]) fprintf(so, " %c:%lld", q, TAGS[q]); fprintf(so, "\n");
    return 0;
}
