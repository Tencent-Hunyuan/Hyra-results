// Syndrome-driven connected-cluster branch and bound for
// exists e (binary, |e| <= W) with H e = 0 and L e != 0 ?
// over DEM columns (each column = set of detectors + observable mask, weight 1).
//
// Completeness argument (see REPORT.md): a minimum-weight logical e* is "minimal": no nonempty proper
// subset e0 has H e0 = 0 and L e0 = 0 (else e* \ e0 is a lighter logical). For each root r with
// allowed columns A(r) (every solution has some image under the symmetry group that contains a root and
// otherwise only columns in A(r)), we enumerate supersets C of {r} that stay inside some e: at each node
// pick an odd detector delta of C; e \ C contains a column covering delta; branch over such columns,
// excluding earlier siblings. A closed (H C = 0) node with L C = 0 is pruned by minimality.
// Lower bound: greedy disjoint packing of odd detectors' free-column neighbourhoods.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <string>
#include <omp.h>
using namespace std;
typedef uint64_t u64;

int nd, no, nc;
vector<vector<int>> cdet;  // column -> dets
vector<u64> cobs;
vector<vector<int>> dcol;  // det -> columns
vector<long long> ordk;    // ordering key
int W;
int NW;  // words in detector bitset

struct Thr {
    vector<uint8_t> st;  // 0 free, 1 chosen, 2 excluded
    vector<int> cnt;     // free columns per det
    vector<u64> S;       // odd detectors
    vector<int> chosen;
    vector<u64> used_mark; u64 used_epoch = 0;
    long long nodes = 0;
    bool found = false; vector<int> wit;
    long long nodelimit = 0; bool aborted = false;
};

static inline void flip(Thr &t, int c) { for (int d : cdet[c]) t.S[d >> 6] ^= 1ULL << (d & 63); }
static inline void excl(Thr &t, int c) { t.st[c] = 2; for (int d : cdet[c]) t.cnt[d]--; }
static inline void unexcl(Thr &t, int c) { t.st[c] = 0; for (int d : cdet[c]) t.cnt[d]++; }

int lower_bound_pack(Thr &t, int bud) {
    // collect odd dets sorted by cnt
    static thread_local vector<pair<int,int>> v; v.clear();
    for (int w = 0; w < NW; w++) { u64 x = t.S[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; int d = w * 64 + b; v.push_back({t.cnt[d], d}); } }
    if (v.empty()) return 0;
    sort(v.begin(), v.end());
    if (v[0].first == 0) return 1 << 20;
    if (++t.used_epoch == 0) abort();  // 64-bit epoch; wrap is unreachable in practice, abort if it ever happens
    int pk = 0;
    for (auto &pr : v) {
        int d = pr.second; bool ok = true;
        for (int c : dcol[d]) if (t.st[c] == 0 && t.used_mark[c] == t.used_epoch) { ok = false; break; }
        if (!ok) continue;
        for (int c : dcol[d]) if (t.st[c] == 0) t.used_mark[c] = t.used_epoch;
        if (++pk > bud) return pk;
    }
    return pk;
}

u64 cur_obs(Thr &t) { u64 o = 0; for (int c : t.chosen) o ^= cobs[c]; return o; }

void dfs(Thr &t) {
    t.nodes++;
    if (t.found || t.aborted) return;
    if (t.nodelimit && t.nodes > t.nodelimit) { t.aborted = true; return; }
    bool empty = true; for (int w = 0; w < NW; w++) if (t.S[w]) { empty = false; break; }
    if (empty) {
        if (cur_obs(t)) { t.found = true; t.wit = t.chosen; }
        return;  // closed & trivial: prune by minimality
    }
    int bud = W - (int)t.chosen.size();
    if (bud <= 0) return;
    int lb = lower_bound_pack(t, bud);
    if (lb > bud) return;
    // branch detector: odd det with min free count
    int best = -1, bc = 1 << 30;
    for (int w = 0; w < NW; w++) { u64 x = t.S[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; int d = w * 64 + b; if (t.cnt[d] < bc) { bc = t.cnt[d]; best = d; } } }
    if (bc == 0) return;
    vector<int> br; for (int c : dcol[best]) if (t.st[c] == 0) br.push_back(c);
    vector<int> ex;
    for (int c : br) {
        excl(t, c); t.st[c] = 1; t.chosen.push_back(c); flip(t, c);
        dfs(t);
        flip(t, c); t.chosen.pop_back();
        // stays excluded (st=2) for later siblings
        t.st[c] = 2; ex.push_back(c);
        if (t.found || t.aborted) break;
    }
    for (int c : ex) unexcl(t, c);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: bnb input W [threads] [nodelimit_per_root]\n"); return 1; }
    FILE *f = fopen(argv[1], "r");
    W = atoi(argv[2]);
    int nthr = argc > 3 ? atoi(argv[3]) : 1;
    long long nl = argc > 4 ? atoll(argv[4]) : 0;
    if (fscanf(f, "%d %d %d", &nd, &no, &nc) != 3) return 2;
    if (no > 64) { fprintf(stderr, "more than 64 observables not supported\n"); return 3; }
    if (W < 1) { fprintf(stderr, "W must be >= 1\n"); return 3; }
    cdet.resize(nc); cobs.resize(nc); ordk.resize(nc); dcol.resize(nd);
    for (int c = 0; c < nc; c++) {
        int w; fscanf(f, "%d", &w); cdet[c].resize(w);
        for (int i = 0; i < w; i++) { fscanf(f, "%d", &cdet[c][i]); dcol[cdet[c][i]].push_back(c); }
        unsigned long long o; long long k; fscanf(f, "%llx %lld", &o, &k); cobs[c] = o; ordk[c] = k;
    }
    int nr; fscanf(f, "%d", &nr); vector<int> roots(nr); for (auto &r : roots) fscanf(f, "%d", &r);
    fclose(f);
    NW = (nd + 63) / 64;
    // weight-1 logicals
    for (int c = 0; c < nc; c++) if (cdet[c].empty() && cobs[c]) { printf("FOUND w=1 col %d\n", c); return 0; }
    vector<long long> rnodes(nr, 0); vector<int> rstat(nr, 0);
    u64 maxep = 0;
    std::atomic<bool> any(false); vector<int> wit;
    auto t0 = chrono::steady_clock::now();
    omp_set_num_threads(nthr);
#pragma omp parallel
    {
        Thr t; t.st.assign(nc, 0); t.cnt.assign(nd, 0); t.S.assign(NW, 0); t.used_mark.assign(nc, 0);
#pragma omp for schedule(dynamic, 1)
        for (int i = 0; i < nr; i++) {
            if (any.load()) continue;
            int r = roots[i];
            // allowed: ordk[c] >= ordk[r], c != r
            for (int c = 0; c < nc; c++) t.st[c] = (ordk[c] >= ordk[r] && c != r) ? 0 : 2;
            for (int d = 0; d < nd; d++) { int k = 0; for (int c : dcol[d]) k += t.st[c] == 0; t.cnt[d] = k; }
            fill(t.S.begin(), t.S.end(), 0); t.chosen.clear();
            t.chosen.push_back(r); flip(t, r);
            t.nodes = 0; t.found = false; t.aborted = false; t.nodelimit = nl;
            dfs(t);
            rnodes[i] = t.nodes; rstat[i] = t.found ? 1 : (t.aborted ? 2 : 0);
            if (t.found) {
#pragma omp critical
                { if (!any.load()) { any = true; wit = t.wit; } }
            }
        }
#pragma omp critical
        { if (t.used_epoch > maxep) maxep = t.used_epoch; }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    long long tot = 0; int nab = 0; long long mx = 0; for (int i = 0; i < nr; i++) { tot += rnodes[i]; nab += rstat[i] == 2; mx = max(mx, rnodes[i]); }
    if (any) {
        printf("FOUND w=%zu cols", wit.size()); for (int c : wit) printf(" %d", c); printf("\n");
    } else if (nab) printf("ABORTED roots=%d\n", nab);
    else printf("NONE W=%d\n", W);
    printf("nodes %lld maxroot %lld roots %d sec %.2f max_pack_calls_per_thread %llu\n", tot, mx, nr, sec, (unsigned long long)maxep);
    if (getenv("BNB_ROOTLOG")) { FILE *g = fopen(getenv("BNB_ROOTLOG"), "w"); for (int i = 0; i < nr; i++) fprintf(g, "%d %lld %d\n", roots[i], rnodes[i], rstat[i]); fclose(g); }
    return 0;
}
