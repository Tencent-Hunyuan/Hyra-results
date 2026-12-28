// Level 2 of the two-level search. For each skeleton y (a strongly minimal logical of the data-effect code E')
// the search explores supersets C of a hypothetical MINIMUM-WEIGHT DEM logical e containing >= 1 column of every
// class in y. NOTE : this is NOT a per-skeleton decision of "a logical containing all classes of y
// exists": closed L-trivial nodes are pruned using GLOBAL minimum weight, and FOUND reports any logical of weight
// <= W met on the way (it need not contain all classes of y). Only the aggregate claim is guaranteed: if any DEM
// logical of weight <= W exists, Level 2 reports FOUND for at least one canonical skeleton.
//
// Soundness (see TWOLEVEL.md): if any DEM logical of weight <= W exists, take a minimum-weight one e*. Its odd
// class set x is an E' logical; an inclusion-minimal logical subset y of x is strongly minimal with
// |y| <= W, and (DEM symmetry + equivariant class map, verified by prep_twolevel.py) some image g(e*) is a
// minimum-weight DEM logical containing a column of every class of the canonical representative g(y).
// The search below enumerates supersets of partial sets C of such a minimum-weight e:
// * root: e contains a column of class k0 (in y); branch over those columns with sibling exclusion;
// * branch on an odd detector (complete: e \ C contains a free column through it), sibling exclusion;
// * closed node: L C != 0 -> FOUND (a genuine logical of weight <= W); L C == 0 -> prune (C nonempty
// proper subset with H C = 0, L C = 0 would make e \ C a lighter logical);
// * prune if some uncovered y-class has no free column left;
// * bound: |e \ C| >= max(pack, u + pack_slack) where u = #uncovered y classes (each needs its own new
// column, columns have one class) and pack_slack = disjoint packing over odd detectors none of whose free
// columns has an uncovered y-class (those detectors need columns that are not y representatives).
//
// lift2 = lift + "extras must cancel" bound. Representatives: the first chosen column of each class of y.
// All other chosen columns are extras. Since sum over e of s(c) = 0 (SPAN) and the representatives' classes
// are exactly y (H_E y = 0), the extras' s-parts XOR to 0 over the whole of e. Hence, at node C, the future
// extras F satisfy XOR_{F} s = v := XOR of s over C's extras, so |F| >= q(v) := min #E' columns whose
// s-parts XOR to v (zero-class columns contribute nothing); computed exactly for q <= 2 (q = 3 means ">= 3").
// Future representatives (u of them) are disjoint from F, and slack-packing detectors are covered by F, so
// |e \ C| >= u + max(q(v), pack_slack).
// usage: lift2 dem.txt cmap.txt ecode.txt ylist.txt W threads [out]
// l2tr4 = l2tr (build with -DNOQ: rule Q is not certified) + streaming for the two-gross rerun:
// E2_STREAM=1 E2_FROM=a E2_TO=b (threads must be 1) write to stdout, as frames (u64 little-endian length, then
// the bytes), the L2 traces of ylist entries a..b-1 in order, and nothing else; the summary goes to stderr.
// The ylist is the image list in the checker's pair order (tg_images.py); the coverage gate is skipped because
// nothing from this producer is reported: tl2check re-checks every block against y computed from (l, w).
#include <cstdio>
#include <map>
#include <string>
#include <cctype>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <chrono>
#include <atomic>
#include <omp.h>
#include "manifest.hpp"
using namespace std;
typedef uint64_t u64;

int nd, no, nc, ne, W, NW; long long manifest_skeletons = -1;
vector<vector<int>> cdet, dcol, bycls;
vector<u64> cobs; vector<int> cmap;

int KW;  // words of s-part (E' rows)
vector<vector<u64>> es;  // s-part of each E' column
vector<u64> el;          // logical part of each E' column
vector<u64> bitkey, efp; // linear fingerprints
#include <unordered_map>
unordered_map<u64, vector<int>> h1; unordered_map<u64, vector<pair<int,int>>> h2;
struct Thr {
    vector<u64> v; u64 hv = 0; vector<uint8_t> isrep;  // extras' s-xor, its fingerprint, rep flag per chosen position
    vector<uint8_t> st, req; vector<int> cnt, cov, cfree; vector<u64> S; vector<int> chosen;
    vector<u64> mark; u64 ep = 0; long long nodes = 0; int u = 0, dead = 0;
    bool found = false; vector<int> wit;
    vector<uint8_t> tr; long long ntag[128] = {0}; char why = 0; int wd = -1, wq = 0; vector<int> wl;  // TRACE (pilot)
};
static bool TRACE = false; long long TAGS[128];
static bool STREAM = false; static long long SFROM = 0, STO = 0;
static void frame_out(const std::vector<uint8_t> &b) {
    uint64_t n = b.size(); unsigned char h[8]; for (int i = 0; i < 8; i++) h[i] = (unsigned char)(n >> (8 * i));
    if (fwrite(h, 1, 8, stdout) != 8 || fwrite(b.data(), 1, n, stdout) != n || fflush(stdout) != 0) { fprintf(stderr, "FATAL stream write\n"); exit(22); }
}
static inline void put(Thr &t, unsigned long long x) { while (x >= 128) { t.tr.push_back((uint8_t)(x | 128)); x >>= 7; } t.tr.push_back((uint8_t)x); }
static inline void tag(Thr &t, char c) { t.ntag[(int)c]++; if (TRACE) t.tr.push_back((uint8_t)c); }
static inline void putv(Thr &t, unsigned long long x) { if (TRACE) put(t, x); }
static inline bool deadk(Thr &t, int k) { return k >= 0 && t.req[k] && t.cov[k] == 0 && t.cfree[k] == 0; }
static inline void flip(Thr &t, int c) { for (int d : cdet[c]) t.S[d >> 6] ^= 1ULL << (d & 63); }
static inline void excl(Thr &t, int c) {
    t.st[c] = 2; for (int d : cdet[c]) t.cnt[d]--;
    int k = cmap[c]; if (k >= 0) { bool b = deadk(t, k); t.cfree[k]--; t.dead += deadk(t, k) - b; }
}
static inline void unexcl(Thr &t, int c) {
    t.st[c] = 0; for (int d : cdet[c]) t.cnt[d]++;
    int k = cmap[c]; if (k >= 0) { bool b = deadk(t, k); t.cfree[k]++; t.dead += deadk(t, k) - b; }
}
// choose: c already excluded (st=2 -> set 1)
static inline void choose(Thr &t, int c) {
    t.st[c] = 1; t.chosen.push_back(c); flip(t, c);
    int k = cmap[c]; bool rep = false;
    if (k >= 0) { bool b = deadk(t, k); if (t.req[k] && t.cov[k] == 0) { t.u--; rep = true; } t.cov[k]++; t.dead += deadk(t, k) - b; }
    t.isrep.push_back(rep);
    if (!rep && k >= 0) { for (int i = 0; i < KW; i++) t.v[i] ^= es[k][i]; t.hv ^= efp[k]; }
}
static inline void unchoose(Thr &t, int c) {
    t.chosen.pop_back(); flip(t, c); t.st[c] = 2;
    bool rep = t.isrep.back(); t.isrep.pop_back();
    int k = cmap[c]; if (k >= 0) { bool b = deadk(t, k); t.cov[k]--; if (t.req[k] && t.cov[k] == 0) t.u++; t.dead += deadk(t, k) - b; }
    if (!rep && k >= 0) { for (int i = 0; i < KW; i++) t.v[i] ^= es[k][i]; t.hv ^= efp[k]; }
}
// q(v) capped at 3: 0 if v = 0; 1 if v = s(k) for some E' column; 2 if v = s(i) ^ s(j); else 3. Hits verified.
int qv(Thr &t) {
#ifdef NOQ
    return 0;
#endif
    bool z = true; for (int i = 0; i < KW; i++) if (t.v[i]) { z = false; break; }
    if (z) return 0;
    auto it = h1.find(t.hv);
    if (it != h1.end()) for (int k : it->second) { bool ok = true; for (int i = 0; i < KW; i++) if (es[k][i] != t.v[i]) { ok = false; break; } if (ok) return 1; }
    auto it2 = h2.find(t.hv);
    if (it2 != h2.end()) for (auto &pr : it2->second) { bool ok = true; for (int i = 0; i < KW; i++) if ((es[pr.first][i] ^ es[pr.second][i]) != t.v[i]) { ok = false; break; } if (ok) return 2; }
    return 3;
}

// returns lower bound on |e \ C| (capped early once > bud)
int bound(Thr &t, int bud) {
    static thread_local vector<pair<int, int>> v, vs; v.clear(); vs.clear();
    for (int w = 0; w < NW; w++) { u64 x = t.S[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; int d = w * 64 + b; v.push_back({t.cnt[d], d}); } }
    if (v.empty()) return 0;
    sort(v.begin(), v.end());
    if (v[0].first == 0) { t.why = 'K'; t.wd = v[0].second; return 1 << 20; }
    // plain packing
    if (++t.ep == 0) abort();
    int pk = 0; t.wl.clear();
    for (auto &pr : v) {
        int d = pr.second; bool ok = true;
        for (int c : dcol[d]) if (t.st[c] == 0 && t.mark[c] == t.ep) { ok = false; break; }
        if (!ok) continue;
        for (int c : dcol[d]) if (t.st[c] == 0) t.mark[c] = t.ep;
        t.wl.push_back(d);
        if (++pk > bud) { t.why = 'P'; return pk; }
    }
    int q = qv(t);
    if (t.u + q > bud) { t.why = 'Q'; t.wq = q; return t.u + q; }
    if (t.u == 0) { if (q > bud) { t.why = 'Q'; t.wq = q; } return max(pk, q); }
    // slack packing
    for (auto &pr : v) {
        int d = pr.second; bool slack = true;
        for (int c : dcol[d]) if (t.st[c] == 0) { int k = cmap[c]; if (k >= 0 && t.req[k] && t.cov[k] == 0) { slack = false; break; } }
        if (slack) vs.push_back(pr);
    }
    if (++t.ep == 0) abort();
    int ps = 0; t.wl.clear();
    for (auto &pr : vs) {
        int d = pr.second; bool ok = true;
        for (int c : dcol[d]) if (t.st[c] == 0 && t.mark[c] == t.ep) { ok = false; break; }
        if (!ok) continue;
        for (int c : dcol[d]) if (t.st[c] == 0) t.mark[c] = t.ep;
        ps++; t.wl.push_back(d);
        if (t.u + ps > bud) break;
    }
    if (t.u + ps > bud) t.why = 'T';
    return max(pk, t.u + max(ps, q));
}

void dfs(Thr &t) {
    t.nodes++;
    if (t.found) return;
    bool empty = true; for (int w = 0; w < NW; w++) if (t.S[w]) { empty = false; break; }
    if (empty) {
        u64 o = 0; for (int c : t.chosen) o ^= cobs[c];
        if (o) { t.found = true; t.wit = t.chosen; tag(t, 'F'); } else tag(t, 'Z');
        return;
    }
    int bud = W - (int)t.chosen.size();
    if (bud <= 0) { tag(t, 'W'); return; }
    if (t.dead) { tag(t, 'D'); return; }
    if (t.u > bud) { tag(t, 'U'); return; }
    t.why = 0;
    if (bound(t, bud) > bud) {
        if (t.why == 'K') { tag(t, 'K'); putv(t, t.wd); }
        else if (t.why == 'P' || t.why == 'T') { tag(t, t.why); putv(t, t.wl.size()); for (int d : t.wl) putv(t, d); }
        else if (t.why == 'Q') { tag(t, 'Q'); putv(t, t.wq); }
        else { fprintf(stderr, "FATAL: prune without a recorded reason\n"); exit(40); }
        return;
    }
    int best = -1, bc = 1 << 30;
    for (int w = 0; w < NW; w++) { u64 x = t.S[w]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; int d = w * 64 + b; if (t.cnt[d] < bc) { bc = t.cnt[d]; best = d; } } }
    if (bc == 0) { tag(t, 'K'); putv(t, best); return; }
    vector<int> br; for (int c : dcol[best]) if (t.st[c] == 0) br.push_back(c);
    tag(t, 'B'); putv(t, best);
    vector<int> ex;
    for (int c : br) {
        excl(t, c); choose(t, c);
        dfs(t);
        unchoose(t, c); ex.push_back(c);
        if (t.found) break;
    }
    for (int c : ex) unexcl(t, c);
}

int main(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "usage: lift2 dem.txt cmap.txt ecode.txt ylist.txt W threads [out]\n"); return 1; }
    FILE *f = fopen(argv[1], "r"); W = atoi(argv[5]); int nthr = atoi(argv[6]);
    if (fscanf(f, "%d %d %d", &nd, &no, &nc) != 3) return 2;
    cdet.resize(nc); cobs.resize(nc); dcol.resize(nd);
    for (int c = 0; c < nc; c++) {
        int w; if (fscanf(f, "%d", &w) != 1) return 2; cdet[c].resize(w);
        for (int i = 0; i < w; i++) { if (fscanf(f, "%d", &cdet[c][i]) != 1) return 2; dcol[cdet[c][i]].push_back(c); }
        unsigned long long o; long long k; if (fscanf(f, "%llx %lld", &o, &k) != 2) return 2; cobs[c] = o;
    }
    fclose(f);
    FILE *g = fopen(argv[2], "r"); int n2; if (fscanf(g, "%d %d", &n2, &ne) != 2 || n2 != nc) return 4;
    cmap.resize(nc); bycls.resize(ne);
    for (int c = 0; c < nc; c++) { if (fscanf(g, "%d", &cmap[c]) != 1) return 4; if (cmap[c] >= 0) bycls[cmap[c]].push_back(c); }
    fclose(g);
    {   // E' s-parts
        FILE *e = fopen(argv[3], "r"); int me, noe, nce; if (fscanf(e, "%d %d %d", &me, &noe, &nce) != 3 || nce != ne) return 6;
        KW = (me + 63) / 64; es.assign(ne, vector<u64>(KW, 0)); el.assign(ne, 0);
        for (int k = 0; k < ne; k++) { int w; if (fscanf(e, "%d", &w) != 1) return 6; for (int i = 0; i < w; i++) { int d; if (fscanf(e, "%d", &d) != 1) return 6; es[k][d >> 6] |= 1ULL << (d & 63); } unsigned long long o; long long kk; if (fscanf(e, "%llx %lld", &o, &kk) != 2) return 6; el[k] = o; }
        fclose(e);
        u64 sd = 0x243F6A8885A308D3ULL; bitkey.resize(64 * KW);
        for (auto &b : bitkey) { sd ^= sd << 13; sd ^= sd >> 7; sd ^= sd << 17; b = sd * 0x9E3779B97F4A7C15ULL; }
        efp.resize(ne);
        for (int k = 0; k < ne; k++) { u64 hh = 0; for (int i = 0; i < KW; i++) { u64 x = es[k][i]; while (x) { int b = __builtin_ctzll(x); x &= x - 1; hh ^= bitkey[64 * i + b]; } } efp[k] = hh; h1[hh].push_back(k); }
        for (int i = 0; i < ne; i++) for (int j = i + 1; j < ne; j++) h2[efp[i] ^ efp[j]].push_back({i, j});
    }
    // ---- coverage gate: refuse unless the skeleton list provably is a complete Level-1 output ----
    // LIFT2_UNGATED=1 (development only: heuristic skeleton lists) skips the gate; the result line then reads
    // RESULT_UNGATED and must never be reported as a lower bound.
    bool ungated = getenv("LIFT2_UNGATED") && atoi(getenv("LIFT2_UNGATED")) == 1;
    TRACE = getenv("TRACE") != nullptr;
    STREAM = getenv("E2_STREAM") != nullptr;
    if (STREAM) {
#ifndef NOQ
        fprintf(stderr, "FATAL: E2_STREAM needs a -DNOQ build\n"); return 9;
#endif
        if (!getenv("E2_FROM") || !getenv("E2_TO") || nthr != 1 || TRACE) { fprintf(stderr, "FATAL: E2_STREAM needs E2_FROM, E2_TO, threads 1, no TRACE dir\n"); return 9; }
        SFROM = atoll(getenv("E2_FROM")); STO = atoll(getenv("E2_TO")); TRACE = true; ungated = true;
    }
    if (!ungated) {
        auto refuse = [&](const char *why) { fprintf(stderr, "REFUSED: %s\n", why); printf("RESULT REFUSED\n"); exit(30); };
        string cm = argv[2]; if (cm.size() < 5 || cm.substr(cm.size() - 5) != ".cmap") refuse("cmap must be <prefix>.cmap");
        map<string, string> B, M;
        if (!read_kv(cm.substr(0, cm.size() - 5) + ".bundle", "twolevel_bundle_v1", B)) refuse("missing/invalid prep bundle");
        if (!read_kv(string(argv[4]) + ".manifest", "level1_manifest_v1", M)) refuse("missing/invalid Level-1 manifest");
        // strict metadata : every key present, hashes are 64 hex chars, integers fully numeric
        for (const char *k : {"binary_sha256", "mode", "code_sha256", "perms_sha256", "W", "nodes", "skeletons", "skeleton_file_sha256", "status"})
            if (!M.count(k) || M[k].empty()) refuse("manifest is missing a required key");
        for (const char *k : {"ecode_sha256", "perms_sha256", "cmap_sha256", "dem_sha256", "cls_sha256"})
            if (!B.count(k) || B[k].empty()) refuse("bundle is missing a required key");
        auto hex64 = [](const string &h) { if (h.size() != 64) return false; for (char ch : h) if (!isxdigit((unsigned char)ch) || isupper((unsigned char)ch)) return false; return true; };
        for (const char *k : {"binary_sha256", "code_sha256", "perms_sha256", "skeleton_file_sha256"}) if (!hex64(M[k])) refuse("manifest hash field malformed");
        for (const char *k : {"ecode_sha256", "perms_sha256", "cmap_sha256", "dem_sha256", "cls_sha256"}) if (!hex64(B[k])) refuse("bundle hash field malformed");
        auto isint = [](const string &v) { if (v.empty() || v.size() > 18) return false; for (char ch : v) if (!isdigit((unsigned char)ch)) return false; return true; };
        for (const char *k : {"W", "nodes", "skeletons"}) if (!isint(M[k])) refuse("manifest integer field malformed");
        if (M["status"] != "COMPLETE") refuse("Level-1 run not complete (sampled, overflowed or aborted)");
        // Producer allowlist : only these reviewed producer builds may certify. Legacy
        // false-COMPLETE artifacts carry binary_sha256 = the sha256sum utility's hash and are refused here.
        static const char *ALLOW[][2] = {
            {"abbd920a9d7c76f83b8593f6f926b3d39b951f7e614e8de80c0332eadf628966", "e1prod"},  // e1prod_s0 (frozen_review1 e1prod.cu 88b01da3, -DGS0)
            {"076c2fdb23f4466389f126f71da52f4952bdf34984fb71dcebc241d4769b5632", "e1prod"},  // e1prod plain (same source)
            {"354ec3209810b975584d21e53f8f49fe1fc744d9da0d5f1b97e895ca0b56b574", "e1s0"},    // CPU reference e1s0.cpp 447a6196 (no checkpoints)
            {"6abbf69b8cba4b58f69acd35573bf9bfafb8868436eebbf9654dd2514aa4727f", "e1enum"},  // CPU reference e1enum.cpp e2d1b9cd (no checkpoints)
        };
        string bin = M["binary_sha256"], mode = M["mode"], kind;
        for (auto &a : ALLOW) if (bin == a[0]) kind = a[1];
        if (kind.empty()) refuse("Level-1 producer binary is not on the reviewed allowlist");
        // exact mode grammar : single-space separated tokens; first token == producer kind exactly; then
        // key=value fields, each at most once, from a fixed set per producer; values canonical.
        {   vector<string> tok; size_t p0 = 0;
            for (;;) { size_t q = mode.find(' ', p0); tok.push_back(mode.substr(p0, q == string::npos ? string::npos : q - p0)); if (q == string::npos) break; p0 = q + 1; }
            for (auto &t : tok) if (t.empty()) refuse("mode: empty token");
            if (tok[0] != kind) refuse("manifest mode does not match the allowlisted producer");
            map<string, string> F;
            for (size_t i = 1; i < tok.size(); i++) { size_t e = tok[i].find('='); if (e == string::npos || e == 0) refuse("mode: malformed field"); string k = tok[i].substr(0, e);
                if (F.count(k)) refuse("mode: duplicate field"); F[k] = tok[i].substr(e + 1); }
            auto canon_int = [](const string &v) { if (v.empty() || v.size() > 9) return false; if (v.size() > 1 && v[0] == '0') return false; for (char ch : v) if (!isdigit((unsigned char)ch)) return false; return true; };
            auto perm_ok = [&](const string &v) { if (v == "default") return true; size_t a = 0; for (;;) { size_t b = v.find(',', a); string x = v.substr(a, b == string::npos ? string::npos : b - a); if (!canon_int(x)) return false; if (b == string::npos) return true; a = b + 1; } };
            if (kind == "e1prod") {
                if (F.size() != 4 || !F.count("ORB_ORDER") || !F.count("key") || !F.count("rounds") || !F.count("reused_chunks")) refuse("mode: e1prod field set is not exact");
                if (!perm_ok(F["ORB_ORDER"])) refuse("mode: bad ORB_ORDER");
                const string &k = F["key"]; if (k.size() != 16) refuse("mode: bad key"); for (char ch : k) if (!isxdigit((unsigned char)ch) || isupper((unsigned char)ch)) refuse("mode: bad key");
                if (!canon_int(F["rounds"]) || F["rounds"] == "0") refuse("mode: bad rounds");
                if (F["reused_chunks"] != "0") refuse("e1prod manifest is not from a fresh never-restarted run");
            } else {
                for (auto &kv : F) if (kv.first != "ORB_ORDER") refuse("mode: unknown field for a CPU reference");
                if (F.count("ORB_ORDER") && !perm_ok(F["ORB_ORDER"])) refuse("mode: bad ORB_ORDER");
            }
        }
        if (atoi(M["W"].c_str()) < W) refuse("Level-1 cap below lift W");
        string hs = sha256_file(argv[4]); if (hs.empty() || hs != M["skeleton_file_sha256"]) refuse("skeleton file differs from the one in the manifest");
        string he = sha256_file(argv[3]); if (he.empty() || he != M["code_sha256"] || he != B["ecode_sha256"]) refuse("ecode differs from Level-1 code / prep bundle");
        if (M["perms_sha256"] != B["perms_sha256"]) refuse("Level-1 symmetry group is not the prep bundle's (perms)");
        if (sha256_file(argv[2]) != B["cmap_sha256"]) refuse("cmap differs from the prep bundle");
        if (sha256_file(argv[1]) != B["dem_sha256"]) refuse("DEM differs from the prep bundle");
        manifest_skeletons = atoll(M["skeletons"].c_str());
    }
    FILE *so = STREAM ? stderr : stdout;
    vector<vector<int>> ys; FILE *h = fopen(argv[4], "r"); int w;
    while (fscanf(h, "%d", &w) == 1) { if (w < 1) return 5; vector<int> y(w); for (auto &x : y) if (fscanf(h, "%d", &x) != 1) return 5; ys.push_back(y); }
    { int ch; while ((ch = fgetc(h)) != EOF) if (!isspace(ch)) { fprintf(stderr, "ylist: trailing garbage\n"); return 5; } }
    if (!ungated && (long long)ys.size() != manifest_skeletons) { fprintf(stderr, "REFUSED: skeleton count != manifest\n"); printf("RESULT REFUSED\n"); return 30; }
    fclose(h);
    // each skeleton: distinct in-range classes, and an E' logical (H_E y = 0, L_E y != 0) of THIS ecode
    for (auto &y : ys) {
        vector<int> z = y; sort(z.begin(), z.end());
        if (unique(z.begin(), z.end()) != z.end()) { fprintf(stderr, "skeleton with repeated class\n"); return 5; }
        vector<u64> sx(KW, 0); u64 lx = 0;
        for (int k : y) { if (k < 0 || k >= ne) { fprintf(stderr, "class id out of range\n"); return 5; } for (int i = 0; i < KW; i++) sx[i] ^= es[k][i]; lx ^= el[k]; }
        for (int i = 0; i < KW; i++) if (sx[i]) { fprintf(stderr, "skeleton is not closed in this ecode (wrong pairing?)\n"); return 5; }
        if (!lx) { fprintf(stderr, "skeleton is logically trivial in this ecode\n"); return 5; }
    }
    for (int c = 0; c < nc; c++) { if (cmap[c] < -1 || cmap[c] >= ne) return 4; if (cmap[c] >= 0 && el[cmap[c]] != cobs[c]) { fprintf(stderr, "cmap/ecode logical mismatch at col %d (wrong pairing?)\n", c); return 4; } }
    for (int c = 0; c < nc; c++) for (int d : cdet[c]) if (d < 0 || d >= nd) return 2;
    NW = (nd + 63) / 64;
    for (int c = 0; c < nc; c++) if (cdet[c].empty() && cobs[c]) { fprintf(so, "FOUND w=1 col %d\n", c); return 0; }
    vector<long long> ynodes(ys.size()); vector<int> yres(ys.size(), 0);
    std::atomic<bool> any(false); vector<int> wit; int wy = -1;
    auto t0 = chrono::steady_clock::now();
    omp_set_num_threads(nthr);
#pragma omp parallel
    {
        Thr t; t.v.assign(KW, 0); t.st.assign(nc, 0); t.req.assign(ne, 0); t.cnt.assign(nd, 0); t.cov.assign(ne, 0); t.cfree.assign(ne, 0);
        t.S.assign(NW, 0); t.mark.assign(nc, 0);
        for (int d = 0; d < nd; d++) t.cnt[d] = dcol[d].size();
        for (int k = 0; k < ne; k++) t.cfree[k] = bycls[k].size();
#pragma omp for schedule(dynamic, 1)
        for (size_t yi = 0; yi < ys.size(); yi++) {
            if (STREAM && ((long long)yi < SFROM || (long long)yi >= STO)) continue;
            auto &y = ys[yi];
            // state is clean here (all free, nothing chosen)
            for (int k : y) t.req[k] = 1;
            t.u = y.size(); t.dead = 0; t.found = false; t.nodes = 0;
            int k0 = y[0]; for (int k : y) if (bycls[k].size() < bycls[k0].size()) k0 = k;
            t.tr.clear(); if (TRACE) { const char *mg = "TL2A"; t.tr.insert(t.tr.end(), mg, mg + 4); put(t, yi); put(t, y.size()); for (int k : y) put(t, k); }
            tag(t, 'R'); putv(t, k0);
            vector<int> ex;
            for (int c : bycls[k0]) {
                excl(t, c); choose(t, c);
                dfs(t);
                unchoose(t, c); ex.push_back(c);
                if (t.found) break;
            }
            for (int c : ex) unexcl(t, c);
            for (int k : y) t.req[k] = 0;
            if (STREAM) { frame_out(t.tr); fprintf(stderr, "y %zu nodes %lld bytes %zu found %d\n", yi, t.nodes, t.tr.size(), (int)t.found); }
            else if (TRACE) { char fn[4096]; snprintf(fn, sizeof fn, "%s/l2_y%06zu.bin", getenv("TRACE"), yi); FILE *tf = fopen(fn, "wb"); if (!tf || fwrite(t.tr.data(), 1, t.tr.size(), tf) != t.tr.size() || fclose(tf)) { fprintf(stderr, "FATAL trace write\n"); exit(21); } }
            ynodes[yi] = t.nodes; yres[yi] = t.found;
            if (t.found) {
#pragma omp critical
                { if (!any) { any = true; wit = t.wit; wy = yi; } }
            }
        }
#pragma omp critical
        for (int q = 0; q < 128; q++) TAGS[q] += t.ntag[q];
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    fprintf(so, "TAGS"); for (int q = 0; q < 128; q++) if (TAGS[q]) fprintf(so, " %c:%lld", q, TAGS[q]); fprintf(so, "\n");
    long long tot = 0, mx = 0; int nf = 0; for (size_t i = 0; i < ys.size(); i++) { tot += ynodes[i]; mx = max(mx, ynodes[i]); nf += yres[i]; }
    if (any) { fprintf(so, "FOUND y#%d w=%zu cols", wy, wit.size()); for (int c : wit) fprintf(so, " %d", c); fprintf(so, "\n"); }
    fprintf(so, "%s %s\n", ungated ? "RESULT_UNGATED(not a certificate)" : "RESULT", any ? "FOUND" : "NONE");
    fprintf(so, "W=%d skeletons %zu found_in %d nodes %lld max_per_y %lld sec %.2f\n", W, ys.size(), nf, tot, mx, sec);
    if (argc > 7) { FILE *o = fopen(argv[7], "w"); for (size_t i = 0; i < ys.size(); i++) fprintf(o, "%zu %lld %d\n", i, ynodes[i], yres[i]); fclose(o); }
    return 0;
}
