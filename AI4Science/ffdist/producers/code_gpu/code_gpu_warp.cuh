// g1q_warp.cuh — warp-cooperative item kernel (v2). One warp runs one item's DFS; the state lives in shared memory;
// lanes work over detectors / columns / words. Same node rule and the same bytes as v1 / e1q:
// - packing order (cnt, d): odd detectors compacted in d order, then taken by cnt value cv = mincnt.. in d order;
// - S0: e1q's sequential GAC replayed exactly. Its pass visits the touched detectors in first-touch order and acts
// at a detector iff (exactly one variable is mixed there) or (none is mixed and the fixed parity misses the target);
// a mixed variable always loses >= 1 value, so "acts" is exactly the CPU's "records a step or fails". The firing
// set is computed from per-variable ALL/ANY bitsets; we jump to the first firing position >= the scan cursor,
// apply it, and continue the pass from the next position (the positions skipped did not fire in this state).
#pragma once
#define FULLM 0xffffffffu
#define DPL ((DW * 64 + 31) / 32)
#define SUSPRES 4096   // scratch reserve for the suspension block

struct WS {
    u64 F[CW], U[CW], S[DW], obs[LWMAX];
    u64 ALL[WMAX + 1][DW], ANY[WMAX + 1][DW];
    u64 P[DW], M1[DW], M2[DW], TS[DW], FB[DW];
    unsigned char cnt[NMAX];
    short cand[WMAX + 1][DDMAX]; unsigned char kc[WMAX + 1], ic[WMAX + 1], nh[WMAX + 1]; short hid[WMAX + 1][2];
    short pkd[WMAX + 2];
    unsigned short odd[NMAX];
    short Dm[WMAX + 1][DDMAX]; unsigned char Dn[WMAX + 1];
    short touched[NMAX];
    short stp_d[SMAX]; unsigned char stp_i[SMAX];
};

struct DevW { const short *cdet; const unsigned char *ccnt; const short *dcol; const unsigned char *dcnt; const u64 *cobs; const int *ordk; const u64 *colbits; };

__device__ __forceinline__ bool wfree(const WS &s, int c) { return (s.F[c >> 6] >> (c & 63)) & 1ULL; }
__device__ __forceinline__ bool cbit(const DevW &D, int c, int d) { return (D.colbits[(size_t)c * DW + (d >> 6)] >> (d & 63)) & 1ULL; }

// column c leaves / re-enters the free set (lane-parallel over its detectors; lane 0 flips the F bit)
__device__ __forceinline__ void wexcl(WS &s, const DevW &D, int c, int lane) {
    if (lane < D.ccnt[c]) s.cnt[D.cdet[c * CDMAX + lane]]--;
    if (lane == 0) s.F[c >> 6] &= ~(1ULL << (c & 63));
    __syncwarp();
}
__device__ __forceinline__ void wunexcl(WS &s, const DevW &D, int c, int lane) {
    if (lane < D.ccnt[c]) s.cnt[D.cdet[c * CDMAX + lane]]++;
    if (lane == 0) s.F[c >> 6] |= 1ULL << (c & 63);
    __syncwarp();
}
__device__ __forceinline__ void wflip(WS &s, const DevW &D, int c, int lane) {
    if (lane < DW) s.S[lane] ^= D.colbits[(size_t)c * DW + lane];
    __syncwarp();
}
// recompute P, M1, M2, FB from ALL/ANY over b variables (lanes w < DW)
__device__ __forceinline__ void wfire(WS &s, int b, int lane) {
    if (lane < DW) {
        u64 P = 0, M1 = 0, M2 = 0;
        for (int i = 0; i < b; i++) { u64 a = s.ALL[i][lane], mx = s.ANY[i][lane] & ~a; P ^= a; M2 |= M1 & mx; M1 |= mx; }
        s.P[lane] = P; s.M1[lane] = M1; s.M2[lane] = M2;
        s.FB[lane] = s.TS[lane] & ((M1 & ~M2) | (~M1 & (P ^ s.S[lane])));
    }
    __syncwarp();
}
__device__ __forceinline__ void wallany(WS &s, const DevW &D, int i, int lane) {
    if (lane < DW) {
        u64 a = ~0ULL, o = 0; int n = s.Dn[i];
        for (int q = 0; q < n; q++) { u64 cb = D.colbits[(size_t)s.Dm[i][q] * DW + lane]; a &= cb; o |= cb; }
        s.ALL[i][lane] = n ? a : 0; s.ANY[i][lane] = o;
    }
    __syncwarp();
}
__device__ __forceinline__ void wput(unsigned char *o, unsigned long long &p, unsigned long long x) { while (x >= 128) { o[p++] = (unsigned char)(x | 128); x >>= 7; } o[p++] = (unsigned char)x; }

extern __shared__ unsigned char g_smem[];
__constant__ int d_LW, d_exact, d_mis, d_misslack, d_quot, d_qhint; __constant__ long long d_exact_steps;

#define QHT 8192   // FPQ slack-2 hash table (power of 2, >= 4 x columns)
// Per-warp global scratch for the packing searches (EXACT: pkg e1q exact_pack; MIS: sibling mis_pack).
#define NQMAX (CW * 64 / 3 + 1)
struct XFrame { int i, j, remain; u64 allowed[DW]; };
struct MFrame { u64 P, chosen; int cur, v, bd, stage; };
struct XS {
    short xc[NMAX]; short xpos[NMAX]; u64 xadj[NMAX][DW]; XFrame fr[WMAX + 3]; short xcur[WMAX + 3];
    u64 qmk[NQMAX]; short tq[64 * DDMAX]; u64 tm[64 * DDMAX]; u64 adj[64]; short lst[64]; MFrame mf[66];
    // FPQ (quotient leaf): local rows, domain columns, pivots, keys; the basis reuses xadj; hash table for slack 2
    short qloc[NMAX]; short qrows[NMAX]; short qdom[(WMAX + 1) * DDMAX]; short qdoff[WMAX + 2]; unsigned char qpiv[NMAX];
    u64 qkl[NMAX]; u64 qht[QHT];
};

__device__ __forceinline__ u64 mix64d(u64 x) { x += 0x9e3779b97f4a7c15ull; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ull; x = (x ^ (x >> 27)) * 0x94d049bb133111ebull; return x ^ (x >> 31); }
__device__ __forceinline__ u64 dfltd(int d) { return mix64d(0x243f6a8885a308d3ull ^ (u64)d) >> 2; }
// EXACT (lane 0): iterative form of e1q's xdfs over candidates xs.xc[0..nc) with adjacency xs.xadj; returns true
// with xs.xcur[0..need) on success. Same visiting order, same step counting, same early exits.
__device__ bool xdfs_dev(XS &x, int nc, int need) {
    int nw = (nc + 63) / 64; long long steps = 0; int ncur = 0, d = 0;
    for (int w = 0; w < nw; w++) { u64 m = ~0ULL; int lo = w * 64; if (nc - lo < 64) m = (1ULL << (nc - lo)) - 1; x.fr[0].allowed[w] = m; }
    x.fr[0].i = 0;
  enter:
    if (ncur >= need) return true;
    if (++steps > d_exact_steps) return false;
    { XFrame &F = x.fr[d]; int remain = 0;
      for (int j = F.i; j < nc; j++) if ((F.allowed[j >> 6] >> (j & 63)) & 1) remain++;
      F.remain = remain; if (ncur + remain < need) goto retfalse;
      F.j = F.i - 1; }
  next:
    { XFrame &F = x.fr[d]; int j = F.j + 1;
      while (j < nc && !((F.allowed[j >> 6] >> (j & 63)) & 1)) j++;
      if (j >= nc) goto retfalse;
      F.j = j; XFrame &C = x.fr[d + 1];
      for (int w = 0; w < nw; w++) C.allowed[w] = F.allowed[w] & ~x.xadj[j][w];
      C.allowed[j >> 6] &= ~(1ULL << (j & 63)); C.i = j + 1;
      x.xcur[ncur++] = x.xc[j]; d++; goto enter; }
  retfalse:
    if (d == 0) return false;
    d--; ncur--;
    if (steps > d_exact_steps) return false;
    { XFrame &F = x.fr[d]; F.remain--; if (ncur + F.remain < need) goto retfalse; }
    goto next;
}
// MIS (lane 0): iterative form of the sibling's mis_rec
__device__ void misrec_dev(XS &x, u64 all, int target, int &best, u64 &bs) {
    int d = 0; x.mf[0].P = all; x.mf[0].cur = 0; x.mf[0].chosen = 0; x.mf[0].stage = 0;
    while (d >= 0) {
        MFrame &F = x.mf[d];
        if (F.stage == 0) {
            if (best >= target) { d--; continue; }
            if (!F.P) { if (F.cur > best) { best = F.cur; bs = F.chosen; } d--; continue; }
            if (F.cur + __popcll(F.P) <= best) { d--; continue; }
            int v = -1, bd = 1 << 30;
            for (u64 t = F.P; t; t &= t - 1) { int u = __ffsll((long long)t) - 1; int dg = __popcll(x.adj[u] & F.P); if (dg < bd) { bd = dg; v = u; if (!dg) break; } }
            F.v = v; F.bd = bd; F.stage = 1;
            MFrame &C = x.mf[d + 1]; C.P = F.P & ~x.adj[v] & ~(1ULL << v); C.cur = F.cur + 1; C.chosen = F.chosen | (1ULL << v); C.stage = 0; d++;
        } else if (F.stage == 1) {
            F.stage = 2;
            if (F.bd > 0) { MFrame &C = x.mf[d + 1]; C.P = F.P & ~(1ULL << F.v); C.cur = F.cur; C.chosen = F.chosen; C.stage = 0; d++; }
        } else d--;
    }
}

__global__ void kernw(DevW D, const int *items, const long long *ioff, long long nitem, unsigned long long *next,
                      unsigned char *scratch, unsigned long long cap, unsigned long long budget,
                      unsigned char *arena, unsigned long long *apos, unsigned long long acap, Res *res,
                      unsigned long long stopAt, XS *xsb) {
    // stopAt = acap - (#warps * cap): a warp takes a new item only while the arena holds < stopAt bytes, so a finished
    // item always fits (no wasted work); items never taken keep status 0 and are re-queued by the host.
    const int lane = threadIdx.x & 31, wib = threadIdx.x >> 5;
    WS &s = ((WS *)g_smem)[wib];
    const int nd_ = d_nd, nc_ = d_nc, W_ = d_W;
    const int gw = blockIdx.x * (blockDim.x >> 5) + wib;
    unsigned char *out = scratch + (size_t)gw * cap;
    XS &x = xsb[gw];
    for (int i = lane; i < NMAX; i += 32) x.xpos[i] = -1;
    for (int i = lane; i < NQMAX; i += 32) x.qmk[i] = 0;
    for (int i = lane; i < NMAX; i += 32) x.qloc[i] = -1;
    for (int i = lane; i < QHT; i += 32) x.qht[i] = 0;
    __syncwarp();
    while (true) {
        unsigned long long it = 0;
        if (lane == 0) it = (*(volatile unsigned long long *)apos >= stopAt) ? (unsigned long long)nitem : atomicAdd(next, 1ULL);
        it = __shfl_sync(FULLM, it, 0);
        if (it >= (unsigned long long)nitem) return;
        const int *p = items + ioff[it];
        int qfrom = p[0]; int nc0 = p[1]; const int *pc = p + 2; int nex = p[2 + nc0]; const int *pe = p + 3 + nc0;
        int root = pc[0]; int ordr = D.ordk[root];
        // ---- item setup
        for (int w = lane; w < CW; w += 32) {
            u64 m = 0;
            for (int b = 0; b < 64; b++) { int c = w * 64 + b; if (c < nc_ && D.ordk[c] >= ordr && c != root && !(d_rootq && c / 3 == root / 3)) m |= 1ULL << b; }
            s.F[w] = m;
        }
        if (lane < DW) s.S[lane] = 0;
        __syncwarp();
        if (lane == 0) {
            for (int q = 0; q < nex; q++) { int c = pe[q]; s.F[c >> 6] &= ~(1ULL << (c & 63)); }
            for (int q = 1; q < nc0; q++) { int c = pc[q]; s.F[c >> 6] &= ~(1ULL << (c & 63)); }
            if (d_qexcl) for (int q = qfrom; q < nc0; q++) { int c = pc[q]; for (int k = 0; k < 3; k++) { int o = (c / 3) * 3 + k; s.F[o >> 6] &= ~(1ULL << (o & 63)); } }
        }
        int nch = nc0; const int LW_ = d_LW;
        if (lane < LW_) s.obs[lane] = 0;
        for (int q = 0; q < nc0; q++) { int c = pc[q]; if (lane < LW_) s.obs[lane] ^= D.cobs[(size_t)c * LW_ + lane]; if (lane < DW) s.S[lane] ^= D.colbits[(size_t)c * DW + lane]; }
        __syncwarp();
        for (int d = lane; d < nd_; d += 32) { int k = 0; for (int j = 0; j < D.dcnt[d]; j++) k += wfree(s, D.dcol[d * DDMAX + j]); s.cnt[d] = k; }
        __syncwarp();
        unsigned long long nodes = 0, pos = 0; int status = 1;
        int lev = 0; bool enter = true;
        while (true) {
            if (enter) {
                enter = false;
                nodes++;
                if (nodes > budget || pos + SUSPRES > cap) { status = 2; nodes--; break; }  // suspend: this node becomes a sub-item
                bool expand = false;
                // ---- A: odd detectors, min (cnt, d)
                unsigned kmin = 0xffffu;
                for (int k = 0; k < DPL; k++) { int d = lane + 32 * k; if (d < nd_ && ((s.S[d >> 6] >> (d & 63)) & 1ULL)) { unsigned key = ((unsigned)s.cnt[d] << 9) | d; kmin = min(kmin, key); } }
                for (int o = 16; o; o >>= 1) kmin = min(kmin, __shfl_xor_sync(FULLM, kmin, o));
                if (kmin == 0xffffu) {
                    if (__ballot_sync(FULLM, lane < LW_ && s.obs[lane] != 0)) { status = 3; break; }
                    if (lane == 0) out[pos] = 'Z'; pos++;
                } else {
                    int bud = W_ - nch;
                    if (bud <= 0) { if (lane == 0) out[pos] = 'W'; pos++; }
                    else {
                        int mincnt = kmin >> 9, best = kmin & 511;
                        if (mincnt == 0) { if (lane == 0) { out[pos] = 'K'; } pos++; { unsigned long long q = pos; if (lane == 0) wput(out, q, best); pos += (best >= 128) ? 2 : 1; } }
                        else {
                            // ---- B: compact odd detectors in d order
                            int nodd = 0;
                            for (int k = 0; k < DPL; k++) { int d = lane + 32 * k; bool od = d < nd_ && ((s.S[d >> 6] >> (d & 63)) & 1ULL);
                                unsigned bm = __ballot_sync(FULLM, od);
                                if (od) s.odd[nodd + __popc(bm & ((1u << lane) - 1))] = ((unsigned)s.cnt[d] << 9) | d;
                                nodd += __popc(bm); }
                            for (int w = lane; w < CW; w += 32) s.U[w] = 0;
                            __syncwarp();
                            // ---- greedy packing in (cnt, d) order
                            int pk = 0;
                            for (int cv = mincnt; cv <= DDMAX && pk <= bud; cv++) {
                                for (int base = 0; base < nodd && pk <= bud; base += 32) {
                                    int j = base + lane; bool m = j < nodd && (s.odd[j] >> 9) == (unsigned)cv;
                                    unsigned bm = __ballot_sync(FULLM, m);
                                    while (bm && pk <= bud) {
                                        int l = __ffs(bm) - 1; bm &= bm - 1;
                                        int d = s.odd[base + l] & 511;
                                        int c = -1; bool fr = false;
                                        if (lane < D.dcnt[d]) { c = D.dcol[d * DDMAX + lane]; fr = wfree(s, c); }
                                        bool conf = fr && ((s.U[c >> 6] >> (c & 63)) & 1ULL);
                                        if (__ballot_sync(FULLM, conf)) continue;
                                        if (fr) atomicOr(&s.U[c >> 6], 1ULL << (c & 63));
                                        if (lane == 0) s.pkd[pk] = d;
                                        pk++;
                                        __syncwarp();
                                    }
                                }
                            }
                            __syncwarp();
                            // ---- MIS (sibling mis_pack; host mis_pack in g1q.cu is the same algorithm)
                            if (d_mis && pk < bud && nodd >= bud && nodd <= 64) {
                                int k = nodd;
                                if (lane == 0) {
                                    for (int i = 0; i < k; i++) x.lst[i] = s.odd[i] & 511;
                                    int nt = 0;
                                    for (int i = 0; i < k; i++) { x.adj[i] = 0; int lastq = -1, dd = x.lst[i];
                                        for (int j = 0; j < D.dcnt[dd]; j++) { int c = D.dcol[dd * DDMAX + j]; if (!wfree(s, c)) continue; int q = c / 3; if (q == lastq) continue; lastq = q; if (!x.qmk[q]) x.tq[nt++] = q; x.qmk[q] |= 1ULL << i; } }
                                    u64 all = k == 64 ? ~0ULL : ((1ULL << k) - 1);
                                    for (int t = 0; t < nt; t++) { int q = x.tq[t]; u64 m = x.qmk[q]; x.tm[t] = m; for (u64 u = m; u; u &= u - 1) x.adj[__ffsll((long long)u) - 1] |= m; x.qmk[q] = 0; }
                                    for (int i = 0; i < k; i++) x.adj[i] &= ~(1ULL << i);
                                    int lb = pk, r = bud, res = lb; bool have = false; u64 S = 0;
                                    {   u64 P = all; int sz = 0;
                                        while (P) { int v = -1, bd = 1 << 30;
                                            for (u64 t = P; t; t &= t - 1) { int u = __ffsll((long long)t) - 1; int dg = __popcll(x.adj[u] & P); if (dg < bd) { bd = dg; v = u; if (!dg) break; } }
                                            S |= 1ULL << v; sz++; P &= ~x.adj[v] & ~(1ULL << v); }
                                        if (sz > lb) { int np = 0; for (u64 u = S; u && np <= r; u &= u - 1) s.pkd[np++] = x.lst[__ffsll((long long)u) - 1]; res = sz; have = true; lb = sz; }
                                    }
                                    if (!(have && res >= r)) {
                                        u64 unc = all; int cover = 0;
                                        while (unc && cover < r) { int bt = -1, bc = 0;
                                            for (int t = 0; t < nt; t++) { int pc2 = __popcll(x.tm[t] & unc); if (pc2 > bc) { bc = pc2; bt = t; } }
                                            if (bc <= 1) { cover += __popcll(unc); unc = 0; break; }
                                            unc &= ~x.tm[bt]; cover++; }
                                        int ub = !unc ? cover : r;
                                        if (!(ub < r - d_misslack || ub <= lb)) {
                                            int best = lb; u64 bs = 0; misrec_dev(x, all, ub, best, bs);
                                            if (bs) { int np = 0; for (u64 u = bs; u && np <= r; u &= u - 1) s.pkd[np++] = x.lst[__ffsll((long long)u) - 1]; res = best; }
                                        }
                                    }
                                    pk = res;
                                }
                                pk = __shfl_sync(FULLM, pk, 0);
                                __syncwarp();
                            }
                            // ---- EXACT (pkg e1q exact_pack): greedy pk in {bud-1, bud} -> look for pk+1
                            if (d_exact && pk <= bud && pk >= bud - 1 && nodd >= pk + 1) {
                                int need = pk + 1; int ncand = 0;
                                for (int cv = 1; cv <= DDMAX; cv++) for (int base = 0; base < nodd; base += 32) {
                                    int j = base + lane; bool m = j < nodd && (s.odd[j] >> 9) == (unsigned)cv;
                                    unsigned bm = __ballot_sync(FULLM, m);
                                    if (m) { int t = ncand + __popc(bm & ((1u << lane) - 1)); x.xc[t] = s.odd[j] & 511; x.xpos[s.odd[j] & 511] = t; }
                                    ncand += __popc(bm);
                                }
                                __syncwarp();
                                int nw = (ncand + 63) / 64;
                                for (int j = lane; j < ncand; j += 32) {
                                    u64 row[DW]; for (int w = 0; w < DW; w++) row[w] = 0;
                                    int dd = x.xc[j];
                                    for (int q = 0; q < D.dcnt[dd]; q++) { int c = D.dcol[dd * DDMAX + q]; if (!wfree(s, c)) continue;
                                        for (int t = 0; t < D.ccnt[c]; t++) { int e = D.cdet[c * CDMAX + t]; int k = x.xpos[e]; if (k >= 0 && k != j) row[k >> 6] |= 1ULL << (k & 63); } }
                                    for (int w = 0; w < nw; w++) x.xadj[j][w] = row[w];
                                }
                                __syncwarp();
                                int ok = 0;
                                if (lane == 0) { ok = xdfs_dev(x, ncand, need); if (ok) for (int i = 0; i < need; i++) s.pkd[i] = x.xcur[i]; }
                                ok = __shfl_sync(FULLM, ok, 0);
                                for (int j = lane; j < ncand; j += 32) x.xpos[x.xc[j]] = -1;
                                __syncwarp();
                                if (ok) pk = need;
                            }
                            if (pk > bud) {
                                if (pos + 8 + 3 * (unsigned long long)pk + SUSPRES > cap) { status = 2; nodes--; break; }
                                if (lane == 0) { int np = min(pk, bud + 1); unsigned long long q = pos; out[q++] = 'P'; wput(out, q, np); for (int i = 0; i < np; i++) wput(out, q, s.pkd[i]); pos = q; }
                                pos = __shfl_sync(FULLM, pos, 0);
                            } else {
                                bool pruned = false;
                                if (pk == bud) {
                                    // ---- S0 (exact e1q order)
                                    int b = pk;
                                    for (int i = 0; i < b; i++) {
                                        int d0 = s.pkd[i]; bool fr = false; int c = -1;
                                        if (lane < D.dcnt[d0]) { c = D.dcol[d0 * DDMAX + lane]; fr = wfree(s, c); }
                                        unsigned bm = __ballot_sync(FULLM, fr);
                                        if (fr) s.Dm[i][__popc(bm & ((1u << lane) - 1))] = c;
                                        if (lane == 0) s.Dn[i] = __popc(bm);
                                    }
                                    __syncwarp();
                                    for (int i = 0; i < b; i++) wallany(s, D, i, lane);
                                    if (lane < DW) s.TS[lane] = 0;
                                    __syncwarp();
                                    // touched list in first-touch order over (i, c in D_i, d in cdet[c])
                                    int nt = 0;
                                    for (int i = 0; i < b; i++) {
                                        int npair = s.Dn[i] * CDMAX;
                                        for (int base = 0; base < npair; base += 32) {
                                            int pidx = base + lane; int q = pidx / CDMAX, t = pidx % CDMAX; int d = -1;
                                            if (pidx < npair) { int c = s.Dm[i][q]; if (t < D.ccnt[c]) d = D.cdet[c * CDMAX + t]; }
                                            unsigned mm = __match_any_sync(FULLM, d < 0 ? -1 - lane : d);
                                            bool first = d >= 0 && (__ffs(mm) - 1) == lane && !((s.TS[d >> 6] >> (d & 63)) & 1ULL);
                                            unsigned bm = __ballot_sync(FULLM, first);
                                            if (first) { s.touched[nt + __popc(bm & ((1u << lane) - 1))] = d; atomicOr(&s.TS[d >> 6], 1ULL << (d & 63)); }
                                            nt += __popc(bm);
                                            __syncwarp();
                                        }
                                    }
                                    int nst = 0, gtd = 0; bool res0 = false;
                                    {   // odd target detector touched by no domain (lowest d)
                                        u64 x = (lane < DW) ? (s.S[lane] & ~s.TS[lane]) : 0;
                                        unsigned bm = __ballot_sync(FULLM, x != 0);
                                        if (bm) { int l = __ffs(bm) - 1; u64 xl = __shfl_sync(FULLM, x, l); gtd = l * 64 + __ffsll((long long)xl) - 1; res0 = true; }
                                    }
                                    if (!res0) {
                                        wfire(s, b, lane);
                                        int cur = 0; bool changed = false;
                                        while (true) {
                                            int fp = -1;
                                            for (int base = cur; base < nt; base += 32) {
                                                int j = base + lane; bool f = false;
                                                if (j < nt) { int d = s.touched[j]; f = (s.FB[d >> 6] >> (d & 63)) & 1ULL; }
                                                unsigned bm = __ballot_sync(FULLM, f);
                                                if (bm) { fp = base + __ffs(bm) - 1; break; }
                                            }
                                            if (fp < 0) { if (changed) { cur = 0; changed = false; continue; } break; }
                                            int d = s.touched[fp];
                                            if (!((s.M1[d >> 6] >> (d & 63)) & 1ULL)) { gtd = d; res0 = true; break; }
                                            // the unique mixed variable at d
                                            bool mx = lane < b && (((s.ANY[lane][d >> 6] & ~s.ALL[lane][d >> 6]) >> (d & 63)) & 1ULL);
                                            int fv = __ffs(__ballot_sync(FULLM, mx)) - 1;
                                            int need = (int)(((s.S[d >> 6] ^ s.P[d >> 6]) >> (d & 63)) & 1ULL);
                                            int n0 = s.Dn[fv]; int c = -1; bool keep = false;
                                            if (lane < n0) { c = s.Dm[fv][lane]; keep = (int)cbit(D, c, d) == need; }
                                            unsigned bm = __ballot_sync(FULLM, keep);
                                            __syncwarp();
                                            if (keep) s.Dm[fv][__popc(bm & ((1u << lane) - 1))] = c;
                                            int k = __popc(bm);
                                            if (lane == 0) { s.Dn[fv] = k; s.stp_d[nst] = d; s.stp_i[nst] = fv; }
                                            nst++;
                                            __syncwarp();
                                            if (k == 0) { gtd = d; res0 = true; break; }
                                            wallany(s, D, fv, lane);
                                            wfire(s, b, lane);
                                            changed = true; cur = fp + 1;
                                        }
                                    }
                                    if (res0) {
                                        pruned = true;
                                        if (pos + 16 + 3 * (unsigned long long)b + 6 * (unsigned long long)nst + SUSPRES > cap) { status = 2; nodes--; break; }
                                        if (lane == 0) { unsigned long long q = pos; out[q++] = 'S'; wput(out, q, b); for (int i = 0; i < b; i++) wput(out, q, s.pkd[i]);
                                            wput(out, q, nst); for (int t = 0; t < nst; t++) { wput(out, q, s.stp_d[t]); wput(out, q, s.stp_i[t]); } wput(out, q, gtd); pos = q; }
                                        pos = __shfl_sync(FULLM, pos, 0);
                                    }
                                }
                                // ---- Q : fingerprint quotient test at slack bud - pk <= 2
                                if (!pruned && d_quot && bud - pk <= 2) {
                                    int sl = bud - pk; bool cut = true;
                                    // domains (free columns of each packed detector, in dcol order)
                                    int nq = 0;
                                    if (lane == 0) x.qdoff[0] = 0;
                                    for (int i = 0; i < pk && cut; i++) {
                                        int d0 = s.pkd[i]; bool fr = false; int c = -1;
                                        if (lane < D.dcnt[d0]) { c = D.dcol[d0 * DDMAX + lane]; fr = wfree(s, c); }
                                        unsigned bm = __ballot_sync(FULLM, fr);
                                        if (fr) x.qdom[nq + __popc(bm & ((1u << lane) - 1))] = c;
                                        nq += __popc(bm); if (lane == 0) x.qdoff[i + 1] = nq;
                                        if (!bm) cut = false;
                                    }
                                    __syncwarp();
                                    int L = 0;
                                    if (cut) {   // local rows in first-touch order over (c in dom, r in cdet[c])
                                        int npair = nq * CDMAX;
                                        for (int base = 0; base < npair; base += 32) {
                                            int pidx = base + lane; int q = pidx / CDMAX, t = pidx % CDMAX; int r = -1;
                                            if (pidx < npair) { int c = x.qdom[q]; if (t < D.ccnt[c]) r = D.cdet[c * CDMAX + t]; }
                                            unsigned mm = __match_any_sync(FULLM, r < 0 ? -1 - lane : r);
                                            bool first = r >= 0 && (__ffs(mm) - 1) == lane && x.qloc[r] < 0;
                                            unsigned bm = __ballot_sync(FULLM, first);
                                            if (first) { int k = L + __popc(bm & ((1u << lane) - 1)); x.qloc[r] = k; x.qrows[k] = r; }
                                            L += __popc(bm);
                                            __syncwarp();
                                        }
                                        int nw = (L + 63) / 64;
                                        for (int p = lane; p < L; p += 32) x.qpiv[p] = 0;
                                        __syncwarp();
                                        if (lane == 0) {   // lowest-pivot elimination of the domain differences, then the key
                                            u64 v[DW];
                                            for (int i = 0; i < pk; i++) {
                                                int b = x.qdom[x.qdoff[i]];
                                                for (int q = x.qdoff[i] + 1; q < x.qdoff[i + 1]; q++) {
                                                    for (int w = 0; w < nw; w++) v[w] = 0;
                                                    int c = x.qdom[q];
                                                    for (int t = 0; t < D.ccnt[c]; t++) { int k = x.qloc[D.cdet[c * CDMAX + t]]; v[k >> 6] ^= 1ull << (k & 63); }
                                                    for (int t = 0; t < D.ccnt[b]; t++) { int k = x.qloc[D.cdet[b * CDMAX + t]]; v[k >> 6] ^= 1ull << (k & 63); }
                                                    int word = 0;
                                                    while (true) {
                                                        while (word < nw && !v[word]) word++;
                                                        if (word == nw) break;
                                                        int p = word * 64 + __ffsll((long long)v[word]) - 1;
                                                        if (!x.qpiv[p]) { x.qpiv[p] = 1; for (int k = word; k < nw; k++) x.xadj[p][k] = v[k]; break; }
                                                        for (int k = word; k < nw; k++) v[k] ^= x.xadj[p][k];
                                                    }
                                                }
                                            }
                                            for (int p = L - 1; p >= 0; p--) {
                                                if (!x.qpiv[p]) { x.qkl[p] = dfltd(x.qrows[p]); continue; }
                                                u64 z = 0; int word = p >> 6;
                                                for (int k = word; k < nw; k++) { u64 y = x.xadj[p][k]; if (k == word) y &= ~(1ull << (p & 63)); while (y) { int j = k * 64 + __ffsll((long long)y) - 1; y &= y - 1; z ^= x.qkl[j]; } }
                                                x.qkl[p] = z;
                                            }
                                        }
                                        __syncwarp();
                                        // goal = key(odd detectors) ^ fp(first column of each domain)
                                        u64 g = 0;
                                        for (int k = 0; k < DPL; k++) { int d = lane + 32 * k; if (d < nd_ && ((s.S[d >> 6] >> (d & 63)) & 1ULL)) { int l = x.qloc[d]; g ^= l >= 0 ? x.qkl[l] : dfltd(d); } }
                                        if (lane < pk) { int c = x.qdom[x.qdoff[lane]]; for (int t = 0; t < D.ccnt[c]; t++) { int r = D.cdet[c * CDMAX + t]; int l = x.qloc[r]; g ^= l >= 0 ? x.qkl[l] : dfltd(r); } }
                                        for (int o = 16; o; o >>= 1) g ^= __shfl_xor_sync(FULLM, g, o);
                                        cut = g != 0;
                                        if (cut && sl >= 1) {   // no single free column hits the goal; for slack 2 also no pair
                                            bool hit = false;
                                            for (int c = lane; c < nc_; c += 32) if (wfree(s, c)) {
                                                u64 f = 0; for (int t = 0; t < D.ccnt[c]; t++) { int r = D.cdet[c * CDMAX + t]; int l = x.qloc[r]; f ^= l >= 0 ? x.qkl[l] : dfltd(r); }
                                                if (f == g) hit = true;
                                                else if (sl >= 2 && f) {   // insert f (open addressing, 0 = empty; f = 0 adds no pair)
                                                    unsigned h = (unsigned)((f * 0x9e3779b97f4a7c15ull) >> 40) & (QHT - 1);
                                                    while (true) { u64 old = atomicCAS(&x.qht[h], 0ull, f); if (old == 0 || old == f) break; h = (h + 1) & (QHT - 1); }
                                                }
                                            }
                                            if (__ballot_sync(FULLM, hit)) cut = false;
                                            __syncwarp();
                                            if (cut && sl >= 2) {
                                                for (int c = lane; c < nc_ && !hit; c += 32) if (wfree(s, c)) {
                                                    u64 f = 0; for (int t = 0; t < D.ccnt[c]; t++) { int r = D.cdet[c * CDMAX + t]; int l = x.qloc[r]; f ^= l >= 0 ? x.qkl[l] : dfltd(r); }
                                                    u64 want = f ^ g; if (!want) continue;
                                                    unsigned h = (unsigned)((want * 0x9e3779b97f4a7c15ull) >> 40) & (QHT - 1);
                                                    while (true) { u64 e = x.qht[h]; if (e == 0) break; if (e == want) { hit = true; break; } h = (h + 1) & (QHT - 1); }
                                                }
                                                if (__ballot_sync(FULLM, hit)) cut = false;
                                            }
                                            if (sl >= 2) { __syncwarp(); for (int i = lane; i < QHT; i += 32) x.qht[i] = 0; }
                                        }
                                        for (int p = lane; p < L; p += 32) x.qloc[x.qrows[p]] = -1;
                                        __syncwarp();
                                    }
                                    if (cut) {
                                        pruned = true;
                                        if (pos + 16 + 3 * (unsigned long long)pk + 12 * (unsigned long long)L + SUSPRES > cap) { status = 2; nodes--; break; }
                                        if (lane == 0) { unsigned long long q = pos; out[q++] = 'Q'; wput(out, q, pk); for (int i = 0; i < pk; i++) wput(out, q, s.pkd[i]);
                                            if (d_qhint) { int k = 0; for (int p = 0; p < L; p++) k += x.qpiv[p]; wput(out, q, k);
                                                for (int p = 0; p < L; p++) if (x.qpiv[p]) { wput(out, q, x.qrows[p]); wput(out, q, x.qkl[p]); } }
                                            pos = q; }
                                        pos = __shfl_sync(FULLM, pos, 0);
                                    }
                                }
                                if (!pruned) {
                                    if (lane == 0) { unsigned long long q = pos; out[q++] = 'B'; wput(out, q, best); pos = q; }
                                    pos = __shfl_sync(FULLM, pos, 0);
                                    bool fr = false; int c = -1;
                                    if (lane < D.dcnt[best]) { c = D.dcol[best * DDMAX + lane]; fr = wfree(s, c); }
                                    unsigned bm = __ballot_sync(FULLM, fr);
                                    if (fr) s.cand[lev][__popc(bm & ((1u << lane) - 1))] = c;
                                    if (lane == 0) { s.kc[lev] = __popc(bm); s.ic[lev] = 0; }
                                    __syncwarp();
                                    expand = true;
                                }
                            }
                        }
                    }
                }
                if (!expand) {
                    if (lev == 0) break;
                    lev--;
                    int c = s.cand[lev][s.ic[lev] - 1];
                    for (int j = 0; j < s.nh[lev]; j++) wunexcl(s, D, s.hid[lev][j], lane);
                    wflip(s, D, c, lane); nch--; if (lane < LW_) s.obs[lane] ^= D.cobs[(size_t)c * LW_ + lane];
                }
            }
            // next child at level lev
            if (s.ic[lev] < s.kc[lev]) {
                int c = s.cand[lev][s.ic[lev]];
                __syncwarp();
                if (lane == 0) s.ic[lev]++;
                wexcl(s, D, c, lane);
                nch++; if (lane < LW_) s.obs[lane] ^= D.cobs[(size_t)c * LW_ + lane]; wflip(s, D, c, lane);
                int nhh = 0;
                if (d_qexcl) for (int k = 0; k < 3; k++) { int o = (c / 3) * 3 + k; if (o != c && wfree(s, o)) { __syncwarp(); if (lane == 0) s.hid[lev][nhh] = o; nhh++; wexcl(s, D, o, lane); } }
                if (lane == 0) s.nh[lev] = nhh;
                __syncwarp();
                lev++; enter = true; continue;
            }
            for (int q = 0; q < s.kc[lev]; q++) wunexcl(s, D, s.cand[lev][q], lane);
            if (lev == 0) break;
            lev--;
            { int c = s.cand[lev][s.ic[lev] - 1];
              for (int j = 0; j < s.nh[lev]; j++) wunexcl(s, D, s.hid[lev][j], lane);
              wflip(s, D, c, lane); nch--; if (lane < LW_) s.obs[lane] ^= D.cobs[(size_t)c * LW_ + lane]; }
        }
        __syncwarp();
        // Suspension (status 2): the bytes so far are a valid prefix of the item's stream. The rest of the stream is
        // the current node's subtree, then, for l = lev-1 .. 0, the subtrees of the untried children cand[l][ic[l]..]
        // (records are preorder and a branch node writes nothing after its children). The path is appended after
        // the prefix as varints: lev, then per level l < lev: kc, ic, cand[0..kc); the host makes the sub-items.
        if (status == 2 && lev == 0) status = 5;
        unsigned long long slen = 0;
        if (status == 2) {
            if (lane == 0) { unsigned long long q = pos; wput(out, q, lev);
                for (int l = 0; l < lev; l++) { wput(out, q, s.kc[l]); wput(out, q, s.ic[l]); for (int j = 0; j < s.kc[l]; j++) wput(out, q, s.cand[l][j]); }
                slen = q - pos; }
            slen = __shfl_sync(FULLM, slen, 0);
            __syncwarp();
        }
        unsigned long long o = 0; int st2 = status;
        if (status == 1 || status == 2) {
            if (lane == 0) o = atomicAdd(apos, pos + slen);
            o = __shfl_sync(FULLM, o, 0);
            if (o + pos + slen > acap) st2 = 4;
            else for (unsigned long long q = lane; q < pos + slen; q += 32) arena[o + q] = out[q];
        }
        if (lane == 0) { Res r; r.status = st2; r.pad = (int)slen; r.nodes = nodes; r.off = o; r.len = pos; res[it] = r; }
        __syncwarp();
    }
}
