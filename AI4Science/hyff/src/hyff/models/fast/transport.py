"""Species-conditioned equivariant transport and its position, cell and feature derivatives."""
from __future__ import annotations

import torch
import triton as tr
import triton.language as tl

from hyff.kernels.fused_messages import _load_message, _load_states, _matvec, _poly, _q, _stv
from hyff.kernels.tensor_vjp import _tensor_vjp_parts


@tr.jit
def _flat_step(x):
    inside = (x > 0.) & (x < 1.)
    t = tl.where(inside, x, .5)
    a, b = 1. / t, 1. / (1. - t)
    tail = tl.exp(-tl.abs(b - a))
    inv = 1. / (1. + tail)
    value = tl.where(b < a, tail * inv, inv)
    deriv = (a*a + b*b) * tail * inv * inv
    return tl.where(inside, value, (x >= 1.).to(tl.float32)), tl.where(inside, deriv, 0.)


@tr.jit
def _envelope(r, valid, CUTOFF: tl.constexpr, WIDTH: tl.constexpr, INNER: tl.constexpr, OUTER: tl.constexpr, C3: tl.constexpr):
    if OUTER > 0.:
        outer, do = _flat_step((CUTOFF - r) / WIDTH)
        inner, di = _flat_step((r - INNER) / (OUTER - INNER))
        return outer*inner*valid, (outer*di/(OUTER-INNER) - inner*do/WIDTH)*valid
    else:
        x = tl.minimum(tl.maximum((CUTOFF - r) / WIDTH, 0.0), 1.0)
        if C3:
            x2 = x * x
            x3 = x2 * x
            value = x2 * x2 * (35.0 - 84.0*x + 70.0*x2 - 20.0*x3) * valid
            y = 1.0 - x
            derivative = -(140.0 / WIDTH) * x3 * y * y * y * valid
        else:
            value = x*x*x*(10.0 - 15.0*x + 6.0*x*x)*valid
            derivative = -30.0*x*x*(1.0-x)*(1.0-x)/WIDTH*valid
        return value, derivative


@tr.jit
def _filters(Coeff, r, ch, mask, C: tl.constexpr, INTERVALS: tl.constexpr,
             CUTOFF: tl.constexpr, WIDTH: tl.constexpr, INNER: tl.constexpr, OUTER: tl.constexpr, C3: tl.constexpr, FIRST: tl.constexpr, LOWER: tl.constexpr):
    O: tl.constexpr = (3 if FIRST else 7)*C
    inv: tl.constexpr = INTERVALS/(CUTOFF-LOWER)
    physical = tl.minimum(tl.maximum(r, LOWER), CUTOFF)
    coordinate = tl.minimum(tl.maximum((physical-LOWER)*inv, 0.0), INTERVALS)
    interval = tl.minimum(coordinate.to(tl.int32), INTERVALS-1)
    x = coordinate-interval
    env, de = _envelope(r, mask, CUTOFF, WIDTH, INNER, OUTER, C3)
    env, de = 0.25*env, 0.25*de
    p0, d0 = _poly(Coeff, interval, x, ch, C, O, inv, 0)
    p1, d1 = _poly(Coeff, interval, x, ch, C, O, inv, 1)
    if FIRST:
        p4, d4 = _poly(Coeff, interval, x, ch, C, O, inv, 2)
        p2 = tl.full((r+ch).shape, 0.0, tl.float32)
        p3, p5, p6, d2, d3, d5, d6 = p2, p2, p2, p2, p2, p2, p2
    else:
        p2, d2 = _poly(Coeff, interval, x, ch, C, O, inv, 2)
        p3, d3 = _poly(Coeff, interval, x, ch, C, O, inv, 3)
        p4, d4 = _poly(Coeff, interval, x, ch, C, O, inv, 4)
        p5, d5 = _poly(Coeff, interval, x, ch, C, O, inv, 5)
        p6, d6 = _poly(Coeff, interval, x, ch, C, O, inv, 6)
    inside = (r >= LOWER) & (r <= CUTOFF)
    return (p0*env, p1*env, p2*env, p3*env, p4*env, p5*env, p6*env,
            d0*env*inside+p0*de, d1*env*inside+p1*de, d2*env*inside+p2*de,
            d3*env*inside+p3*de, d4*env*inside+p4*de, d5*env*inside+p5*de, d6*env*inside+p6*de)


@tr.jit
def _species_pair_id(Species, PairLookup, center, neighbor, valid, NSPEC: tl.constexpr):
    species_i = tl.load(Species + center).to(tl.int32)
    species_j = tl.load(Species + neighbor, valid, 0).to(tl.int32)
    return tl.load(PairLookup + species_i * NSPEC + species_j)


@tr.jit
def _geom_bn1(P, Cell, Neighbors, Shifts, node, slot, counts, K: tl.constexpr):
    """Load geometry for BM atoms at scalar neighbor index ``slot`` (zero BN dim)."""
    in_row = (slot < counts) & (slot < K)
    j = tl.load(Neighbors + node * K + slot, in_row, -1)
    valid = in_row & (j >= 0)
    j_safe = tl.maximum(j, 0)
    sx = tl.load(Shifts + (node * K + slot) * 3 + 0, valid, 0).to(tl.float32)
    sy = tl.load(Shifts + (node * K + slot) * 3 + 1, valid, 0).to(tl.float32)
    sz = tl.load(Shifts + (node * K + slot) * 3 + 2, valid, 0).to(tl.float32)
    dx = tl.load(P + j_safe * 3 + 0) - tl.load(P + node * 3 + 0) + sx * tl.load(Cell + 0) + sy * tl.load(Cell + 3) + sz * tl.load(Cell + 6)
    dy = tl.load(P + j_safe * 3 + 1) - tl.load(P + node * 3 + 1) + sx * tl.load(Cell + 1) + sy * tl.load(Cell + 4) + sz * tl.load(Cell + 7)
    dz = tl.load(P + j_safe * 3 + 2) - tl.load(P + node * 3 + 2) + sx * tl.load(Cell + 2) + sy * tl.load(Cell + 5) + sz * tl.load(Cell + 8)
    dx = tl.where(valid, dx, 1.0)
    dy = tl.where(valid, dy, 0.0)
    dz = tl.where(valid, dz, 0.0)
    r = tl.maximum(tl.sqrt(dx * dx + dy * dy + dz * dz), 1e-12)
    ux = tl.where(valid, dx / r, 0.0)
    uy = tl.where(valid, dy / r, 0.0)
    uz = tl.where(valid, dz / r, 0.0)
    return (j_safe, valid, r, ux, uy, uz, sx, sy, sz)


@tr.jit
def _sum_neighbor_lanes(value, atoms: tl.constexpr, slots: tl.constexpr, channels: tl.constexpr):
    return tl.sum(tl.reshape(value, (atoms, slots, channels)), 1)


@tr.jit
def _sum_neighbor_channels(value, mask, atoms: tl.constexpr, slots: tl.constexpr, channels: tl.constexpr):
    return tl.sum(tl.reshape(tl.where(mask, value, 0.), (atoms, slots * channels)), 1)


@tr.jit
def _messages_v2_forward(P, Cell, Neighbors, Shifts, Counts, M, R, V, T, Coeff, Species, PairLookup, Sout, Vout, Tout, Degree, C: tl.constexpr, K: tl.constexpr, N: tl.constexpr, INTERVALS: tl.constexpr, NSPEC: tl.constexpr, BANK_STRIDE: tl.constexpr, CUTOFF: tl.constexpr, WIDTH: tl.constexpr, INNER: tl.constexpr, OUTER: tl.constexpr, C3: tl.constexpr, FIRST: tl.constexpr, LOWER: tl.constexpr, USE_RECEIVER: tl.constexpr, BM: tl.constexpr, BC: tl.constexpr, BS: tl.constexpr):
    raw_node = tl.program_id(0) * BM + tl.arange(0, BM)
    lane = tl.arange(0, BM * BS)
    node = tl.minimum(tl.program_id(0) * BM + lane // BS, N - 1)
    tile = tl.program_id(1)
    ch = tile * BC + tl.arange(0, BC)
    channel = ch[None, :]
    counts = tl.load(Counts + node)
    if USE_RECEIVER:
        r0, r1, r2, r3, r4, r5, r6 = _load_message(R, node[:, None], channel, C, FIRST)
    z = tl.full((BM * BS, BC), 0.0, tl.float32)
    ss, sx, sy, sz, s0, s1, s2, s3, s4 = (z, z, z, z, z, z, z, z, z)
    deg = tl.full((BM * BS,), 0.0, tl.float32)
    max_cnt = tl.max(counts, 0)
    for chunk in range(tl.cdiv(max_cnt, BS)):
        slot = chunk * BS + lane % BS
        j, valid, d, ux, uy, uz, _sx, _sy, _sz = _geom_bn1(P, Cell, Neighbors, Shifts, node, slot, counts, K)
        pair_id = _species_pair_id(Species, PairLookup, node, j, valid, NSPEC)
        u, v, w = (ux[:, None], uy[:, None], uz[:, None])
        if tile == 0:
            env, _ed = _envelope(d, valid, CUTOFF, WIDTH, INNER, OUTER, C3)
            deg += env
        w0, w1, w2, w3, w4, w5, w6, _d0, _d1, _d2, _d3, _d4, _d5, _d6 = _filters(Coeff + pair_id[:, None] * BANK_STRIDE, d[:, None], channel, valid[:, None], C, INTERVALS, CUTOFF, WIDTH, INNER, OUTER, C3, FIRST, LOWER)
        m0, m1, m2, m3, m4, m5, m6 = _load_message(M, j[:, None], channel, C, FIRST)
        if USE_RECEIVER:
            a0, a1, a4 = (m0 * r0 * w0, m1 * r1 * w1, m4 * r4 * w4)
        else:
            a0, a1, a4 = (m0 * w0, m1 * w1, m4 * w4)
        q0, q1, q2, q3, q4 = _q(u, v, w)
        if FIRST:
            ss += a0
            sx += a1 * u
            sy += a1 * v
            sz += a1 * w
            s0 += a4 * q0
            s1 += a4 * q1
            s2 += a4 * q2
            s3 += a4 * q3
            s4 += a4 * q4
        else:
            if USE_RECEIVER:
                a2, a3, a5, a6 = (m2 * r2 * w2, m3 * r3 * w3, m5 * r5 * w5, m6 * r6 * w6)
            else:
                a2, a3, a5, a6 = (m2 * w2, m3 * w3, m5 * w5, m6 * w6)
            vx, vy, vz, t0, t1, t2, t3, t4 = _load_states(V, T, j[:, None], channel, C)
            tx, ty, tz = _matvec(t0, t1, t2, t3, t4, u, v, w)
            b0, b1, b2, b3, b4 = _stv(vx, vy, vz, u, v, w)
            ss += a0 + a6 * (vx * u + vy * v + vz * w) + a3 * (tx * u + ty * v + tz * w)
            sx += a2 * vx + a1 * u + a3 * tx
            sy += a2 * vy + a1 * v + a3 * ty
            sz += a2 * vz + a1 * w + a3 * tz
            s0 += a5 * t0 + a4 * q0 + a6 * b0
            s1 += a5 * t1 + a4 * q1 + a6 * b1
            s2 += a5 * t2 + a4 * q2 + a6 * b2
            s3 += a5 * t3 + a4 * q3 + a6 * b3
            s4 += a5 * t4 + a4 * q4 + a6 * b4
    out_n = raw_node[:, None]
    omask = (out_n < N) & (channel < C)
    tl.store(Sout + out_n * C + channel, _sum_neighbor_lanes(ss, BM, BS, BC), omask)
    vbase = out_n * 3 * C + channel
    tl.store(Vout + vbase, _sum_neighbor_lanes(sx, BM, BS, BC), omask)
    tl.store(Vout + vbase + C, _sum_neighbor_lanes(sy, BM, BS, BC), omask)
    tl.store(Vout + vbase + 2 * C, _sum_neighbor_lanes(sz, BM, BS, BC), omask)
    tbase = out_n * 5 * C + channel
    tl.store(Tout + tbase, _sum_neighbor_lanes(s0, BM, BS, BC), omask)
    tl.store(Tout + tbase + C, _sum_neighbor_lanes(s1, BM, BS, BC), omask)
    tl.store(Tout + tbase + 2 * C, _sum_neighbor_lanes(s2, BM, BS, BC), omask)
    tl.store(Tout + tbase + 3 * C, _sum_neighbor_lanes(s3, BM, BS, BC), omask)
    tl.store(Tout + tbase + 4 * C, _sum_neighbor_lanes(s4, BM, BS, BC), omask)
    if tile == 0:
        tl.store(Degree + raw_node, tl.sum(tl.reshape(deg, (BM, BS)), 1), raw_node < N)


@tr.jit
def _messages_v2_backward_scalar(P, Cell, Neighbors, Shifts, Counts, M, Coeff, Species, PairLookup, GS, GV, GT, GD, GM, GP, GC, C: tl.constexpr, K: tl.constexpr, N: tl.constexpr, INTERVALS: tl.constexpr, NSPEC: tl.constexpr, BANK_STRIDE: tl.constexpr, CUTOFF: tl.constexpr, WIDTH: tl.constexpr, INNER: tl.constexpr, OUTER: tl.constexpr, C3: tl.constexpr, LOWER: tl.constexpr, NEED_NODE: tl.constexpr, NEED_CELL: tl.constexpr, BM: tl.constexpr, BC: tl.constexpr, BS: tl.constexpr):
    """Accumulate both directed contributions to each scalar-source atom without atomics."""
    raw_node = tl.program_id(0) * BM + tl.arange(0, BM)
    lane = tl.arange(0, BM * BS)
    node = tl.minimum(tl.program_id(0) * BM + lane // BS, N - 1)
    tile = tl.program_id(1)
    ch = tile * BC + tl.arange(0, BC)
    channel = ch[None, :]
    counts = tl.load(Counts + node)
    own0, own1, _o2, _o3, own4, _o5, _o6 = _load_message(M, node[:, None], channel, C, True)
    ogs = tl.load(GS + node[:, None] * C + channel, channel < C, 0.0)
    ogx, ogy, ogz, og0, og1, og2, og3, og4 = _load_states(GV, GT, node[:, None], channel, C)
    ogd = tl.load(GD + node)
    z = tl.full((BM * BS, BC), 0.0, tl.float32)
    sm0, sm1, sm4, spx, spy, spz = (z, z, z, z, z, z)
    c00, c01, c02, c10, c11, c12, c20, c21, c22 = (z, z, z, z, z, z, z, z, z)
    max_cnt = tl.max(counts, 0)
    for chunk in range(tl.cdiv(max_cnt, BS)):
        slot = chunk * BS + lane % BS
        j, valid, d, ux, uy, uz, sx_s, sy_s, sz_s = _geom_bn1(P, Cell, Neighbors, Shifts, node, slot, counts, K)
        pair_id = _species_pair_id(Species, PairLookup, node, j, valid, NSPEC)
        u, v, w = (ux[:, None], uy[:, None], uz[:, None])
        w0, w1, _w2, _w3, w4, _w5, _w6, d0, d1, _d2, _d3, d4, _d5, _d6 = _filters(Coeff + pair_id[:, None] * BANK_STRIDE, d[:, None], channel, valid[:, None], C, INTERVALS, CUTOFF, WIDTH, INNER, OUTER, C3, True, LOWER)
        gs = tl.load(GS + j[:, None] * C + channel, channel < C, 0.0)
        gx, gy, gz, g0, g1, g2, g3, g4 = _load_states(GV, GT, j[:, None], channel, C)
        m0, m1, _m2, _m3, m4, _m5, _m6 = _load_message(M, j[:, None], channel, C, True)
        q0, q1, q2, q3, q4 = _q(u, v, w)
        bx = m1 * ogx - own1 * gx
        by = m1 * ogy - own1 * gy
        bz = m1 * ogz - own1 * gz
        a0 = m4 * og0 + own4 * g0
        a1 = m4 * og1 + own4 * g1
        a2 = m4 * og2 + own4 * g2
        a3 = m4 * og3 + own4 * g3
        a4 = m4 * og4 + own4 * g4
        vproj = bx * u + by * v + bz * w
        tproj = a0 * q0 + a1 * q1 + a2 * q2 + a3 * q3 + a4 * q4
        ax, ay, az = _matvec(a0, a1, a2, a3, a4, u, v, w)
        _env_u, env_d = _envelope(d, valid, CUTOFF, WIDTH, INNER, OUTER, C3)
        is_ch0 = channel == 0
        dg_tot = (env_d * (ogd + tl.load(GD + j)))[:, None] * is_ch0
        radial = d0 * (own0 * gs + m0 * ogs) + d1 * vproj + d4 * tproj + dg_tot
        ang_proj = w1 * vproj + 2.0 * w4 * tproj
        spx -= radial * u + (w1 * bx + 2.0 * w4 * ax - ang_proj * u) / d[:, None]
        spy -= radial * v + (w1 * by + 2.0 * w4 * ay - ang_proj * v) / d[:, None]
        spz -= radial * w + (w1 * bz + 2.0 * w4 * az - ang_proj * w) / d[:, None]
        if NEED_NODE:
            sm0 += w0 * gs
            sm1 -= w1 * (gx * u + gy * v + gz * w)
            sm4 += w4 * (g0 * q0 + g1 * q1 + g2 * q2 + g3 * q3 + g4 * q4)
        if NEED_CELL:
            f1_b = ogx * u + ogy * v + ogz * w
            f4_b = og0 * q0 + og1 * q1 + og2 * q2 + og3 * q3 + og4 * q4
            ogux, oguy, oguz = _matvec(og0, og1, og2, og3, og4, u, v, w)
            br = m0 * d0 * ogs + m1 * d1 * f1_b + m4 * d4 * f4_b + (env_d * ogd)[:, None] * is_ch0
            bang_x = m1 * w1 * ogx + 2.0 * m4 * w4 * ogux
            bang_y = m1 * w1 * ogy + 2.0 * m4 * w4 * oguy
            bang_z = m1 * w1 * ogz + 2.0 * m4 * w4 * oguz
            bproj = bang_x * u + bang_y * v + bang_z * w
            fx_b = br * u + (bang_x - bproj * u) / d[:, None]
            fy_b = br * v + (bang_y - bproj * v) / d[:, None]
            fz_b = br * w + (bang_z - bproj * w) / d[:, None]
            c00 += sx_s[:, None] * fx_b
            c01 += sx_s[:, None] * fy_b
            c02 += sx_s[:, None] * fz_b
            c10 += sy_s[:, None] * fx_b
            c11 += sy_s[:, None] * fy_b
            c12 += sy_s[:, None] * fz_b
            c20 += sz_s[:, None] * fx_b
            c21 += sz_s[:, None] * fy_b
            c22 += sz_s[:, None] * fz_b
    out_n = raw_node[:, None]
    omask = (out_n < N) & (channel < C)
    if NEED_NODE:
        base = out_n * 3 * C + channel
        tl.store(GM + base, _sum_neighbor_lanes(sm0, BM, BS, BC), omask)
        tl.store(GM + base + C, _sum_neighbor_lanes(sm1, BM, BS, BC), omask)
        tl.store(GM + base + 2 * C, _sum_neighbor_lanes(sm4, BM, BS, BC), omask)
    NT: tl.constexpr = ((C + BC - 1) // BC)
    vm = raw_node < N
    cm = channel < C
    tl.store(GP + (raw_node * 3 + 0) * NT + tile, _sum_neighbor_channels(spx, cm, BM, BS, BC), vm)
    tl.store(GP + (raw_node * 3 + 1) * NT + tile, _sum_neighbor_channels(spy, cm, BM, BS, BC), vm)
    tl.store(GP + (raw_node * 3 + 2) * NT + tile, _sum_neighbor_channels(spz, cm, BM, BS, BC), vm)
    if NEED_CELL:
        tl.store(GC + (raw_node * 9 + 0) * NT + tile, _sum_neighbor_channels(c00, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 1) * NT + tile, _sum_neighbor_channels(c01, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 2) * NT + tile, _sum_neighbor_channels(c02, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 3) * NT + tile, _sum_neighbor_channels(c10, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 4) * NT + tile, _sum_neighbor_channels(c11, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 5) * NT + tile, _sum_neighbor_channels(c12, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 6) * NT + tile, _sum_neighbor_channels(c20, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 7) * NT + tile, _sum_neighbor_channels(c21, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 8) * NT + tile, _sum_neighbor_channels(c22, cm, BM, BS, BC), vm)


@tr.jit
def _messages_v2_backward_tensor(P, Cell, Neighbors, Shifts, Counts, M, V, T, Coeff, Species, PairLookup, GS, GV, GT, GD, GM, GVI, GTI, GP, GC, C: tl.constexpr, K: tl.constexpr, N: tl.constexpr, INTERVALS: tl.constexpr, NSPEC: tl.constexpr, BANK_STRIDE: tl.constexpr, CUTOFF: tl.constexpr, WIDTH: tl.constexpr, INNER: tl.constexpr, OUTER: tl.constexpr, C3: tl.constexpr, LOWER: tl.constexpr, NEED_NODE: tl.constexpr, NEED_CELL: tl.constexpr, BM: tl.constexpr, BC: tl.constexpr, BS: tl.constexpr):
    """Accumulate feature, coordinate and cell derivatives for all seven paths."""
    raw_node = tl.program_id(0) * BM + tl.arange(0, BM)
    lane = tl.arange(0, BM * BS)
    node = tl.minimum(tl.program_id(0) * BM + lane // BS, N - 1)
    tile = tl.program_id(1)
    ch = tile * BC + tl.arange(0, BC)
    channel = ch[None, :]
    counts = tl.load(Counts + node)
    own0, own1, own2, own3, own4, own5, own6 = _load_message(M, node[:, None], channel, C, False)
    ovx, ovy, ovz, ot0, ot1, ot2, ot3, ot4 = _load_states(V, T, node[:, None], channel, C)
    ogs = tl.load(GS + node[:, None] * C + channel, channel < C, 0.0)
    ogx, ogy, ogz, og0, og1, og2, og3, og4 = _load_states(GV, GT, node[:, None], channel, C)
    ogd = tl.load(GD + node)
    z = tl.full((BM * BS, BC), 0.0, tl.float32)
    sm0, sm1, sm2, sm3, sm4, sm5, sm6 = (z, z, z, z, z, z, z)
    svx, svy, svz, st0, st1, st2, st3, st4 = (z, z, z, z, z, z, z, z)
    spx, spy, spz = (z, z, z)
    c00, c01, c02, c10, c11, c12, c20, c21, c22 = (z, z, z, z, z, z, z, z, z)
    max_cnt = tl.max(counts, 0)
    for chunk in range(tl.cdiv(max_cnt, BS)):
        slot = chunk * BS + lane % BS
        j, valid, d, ux, uy, uz, sx_s, sy_s, sz_s = _geom_bn1(P, Cell, Neighbors, Shifts, node, slot, counts, K)
        pair_id = _species_pair_id(Species, PairLookup, node, j, valid, NSPEC)
        u, v, w = (ux[:, None], uy[:, None], uz[:, None])
        w0, w1, w2, w3, w4, w5, w6, d0, d1, d2, d3, d4, d5, d6 = _filters(Coeff + pair_id[:, None] * BANK_STRIDE, d[:, None], channel, valid[:, None], C, INTERVALS, CUTOFF, WIDTH, INNER, OUTER, C3, False, LOWER)
        gs = tl.load(GS + j[:, None] * C + channel, channel < C, 0.0)
        gx, gy, gz, g0, g1, g2, g3, g4 = _load_states(GV, GT, j[:, None], channel, C)
        a0, a1, a2, a3, a4, a5, a6, avx, avy, avz, at0, at1, at2, at3, at4, ar, ax, ay, az = _tensor_vjp_parts(own0, own1, own2, own3, own4, own5, own6, ovx, ovy, ovz, ot0, ot1, ot2, ot3, ot4, gs, gx, gy, gz, g0, g1, g2, g3, g4, -u, -v, -w, w0, w1, w2, w3, w4, w5, w6, d0, d1, d2, d3, d4, d5, d6)
        if NEED_NODE:
            sm0 += a0
            sm1 += a1
            sm2 += a2
            sm3 += a3
            sm4 += a4
            sm5 += a5
            sm6 += a6
            svx += avx
            svy += avy
            svz += avz
            st0 += at0
            st1 += at1
            st2 += at2
            st3 += at3
            st4 += at4
        m0, m1, m2, m3, m4, m5, m6 = _load_message(M, j[:, None], channel, C, False)
        vx, vy, vz, t0, t1, t2, t3, t4 = _load_states(V, T, j[:, None], channel, C)
        _b0, _b1, _b2, _b3, _b4, _b5, _b6, _bvx, _bvy, _bvz, _bt0, _bt1, _bt2, _bt3, _bt4, br, bx, by, bz = _tensor_vjp_parts(m0, m1, m2, m3, m4, m5, m6, vx, vy, vz, t0, t1, t2, t3, t4, ogs, ogx, ogy, ogz, og0, og1, og2, og3, og4, u, v, w, w0, w1, w2, w3, w4, w5, w6, d0, d1, d2, d3, d4, d5, d6)
        _env_u2, env_d = _envelope(d, valid, CUTOFF, WIDTH, INNER, OUTER, C3)
        is_ch0 = channel == 0
        dg_own = (env_d * ogd)[:, None] * is_ch0
        dg_other = (env_d * tl.load(GD + j))[:, None] * is_ch0
        dx = bx - ax
        dy = by - ay
        dz = bz - az
        proj = dx * u + dy * v + dz * w
        radial = ar + br + dg_own + dg_other
        spx -= radial * u + (dx - proj * u) / d[:, None]
        spy -= radial * v + (dy - proj * v) / d[:, None]
        spz -= radial * w + (dz - proj * w) / d[:, None]
        if NEED_CELL:
            bproj = bx * u + by * v + bz * w
            br_tot = br + dg_own
            fx_b = br_tot * u + (bx - bproj * u) / d[:, None]
            fy_b = br_tot * v + (by - bproj * v) / d[:, None]
            fz_b = br_tot * w + (bz - bproj * w) / d[:, None]
            c00 += sx_s[:, None] * fx_b
            c01 += sx_s[:, None] * fy_b
            c02 += sx_s[:, None] * fz_b
            c10 += sy_s[:, None] * fx_b
            c11 += sy_s[:, None] * fy_b
            c12 += sy_s[:, None] * fz_b
            c20 += sz_s[:, None] * fx_b
            c21 += sz_s[:, None] * fy_b
            c22 += sz_s[:, None] * fz_b
    out_n = raw_node[:, None]
    omask = (out_n < N) & (channel < C)
    if NEED_NODE:
        base = out_n * 7 * C + channel
        tl.store(GM + base + 0 * C, _sum_neighbor_lanes(sm0, BM, BS, BC), omask)
        tl.store(GM + base + 1 * C, _sum_neighbor_lanes(sm1, BM, BS, BC), omask)
        tl.store(GM + base + 2 * C, _sum_neighbor_lanes(sm2, BM, BS, BC), omask)
        tl.store(GM + base + 3 * C, _sum_neighbor_lanes(sm3, BM, BS, BC), omask)
        tl.store(GM + base + 4 * C, _sum_neighbor_lanes(sm4, BM, BS, BC), omask)
        tl.store(GM + base + 5 * C, _sum_neighbor_lanes(sm5, BM, BS, BC), omask)
        tl.store(GM + base + 6 * C, _sum_neighbor_lanes(sm6, BM, BS, BC), omask)
        vbase = out_n * 3 * C + channel
        tl.store(GVI + vbase + 0 * C, _sum_neighbor_lanes(svx, BM, BS, BC), omask)
        tl.store(GVI + vbase + 1 * C, _sum_neighbor_lanes(svy, BM, BS, BC), omask)
        tl.store(GVI + vbase + 2 * C, _sum_neighbor_lanes(svz, BM, BS, BC), omask)
        tbase = out_n * 5 * C + channel
        tl.store(GTI + tbase + 0 * C, _sum_neighbor_lanes(st0, BM, BS, BC), omask)
        tl.store(GTI + tbase + 1 * C, _sum_neighbor_lanes(st1, BM, BS, BC), omask)
        tl.store(GTI + tbase + 2 * C, _sum_neighbor_lanes(st2, BM, BS, BC), omask)
        tl.store(GTI + tbase + 3 * C, _sum_neighbor_lanes(st3, BM, BS, BC), omask)
        tl.store(GTI + tbase + 4 * C, _sum_neighbor_lanes(st4, BM, BS, BC), omask)
    NT: tl.constexpr = ((C + BC - 1) // BC)
    vm = raw_node < N
    cm = channel < C
    tl.store(GP + (raw_node * 3 + 0) * NT + tile, _sum_neighbor_channels(spx, cm, BM, BS, BC), vm)
    tl.store(GP + (raw_node * 3 + 1) * NT + tile, _sum_neighbor_channels(spy, cm, BM, BS, BC), vm)
    tl.store(GP + (raw_node * 3 + 2) * NT + tile, _sum_neighbor_channels(spz, cm, BM, BS, BC), vm)
    if NEED_CELL:
        tl.store(GC + (raw_node * 9 + 0) * NT + tile, _sum_neighbor_channels(c00, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 1) * NT + tile, _sum_neighbor_channels(c01, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 2) * NT + tile, _sum_neighbor_channels(c02, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 3) * NT + tile, _sum_neighbor_channels(c10, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 4) * NT + tile, _sum_neighbor_channels(c11, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 5) * NT + tile, _sum_neighbor_channels(c12, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 6) * NT + tile, _sum_neighbor_channels(c20, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 7) * NT + tile, _sum_neighbor_channels(c21, cm, BM, BS, BC), vm)
        tl.store(GC + (raw_node * 9 + 8) * NT + tile, _sum_neighbor_channels(c22, cm, BM, BS, BC), vm)


class _MessagesV2CudaFn(torch.autograd.Function):

    @staticmethod
    def forward(ctx, position, cell, neighbors, shifts, counts, message, vector, tensor, coefficients, species, pair_lookup, domain, width, first):
        message = message.contiguous()
        vector = vector.contiguous()
        tensor = tensor.contiguous()
        n, c = (vector.shape[0], vector.shape[-1])
        out_s = position.new_empty((n, c))
        out_v = torch.empty_like(vector)
        out_t = torch.empty_like(tensor)
        degree = position.new_empty(n)
        # Keep eight atom-neighbor pairs in flight. The tensor path benefits
        # from more independent neighbors per atom than the scalar-source path.
        bm, bs = (4, 2) if first else (2, 4)
        bc = 8 if c <= 8 else 16
        warps = 2 if bm * bs * bc <= 64 else 4
        nt = tr.cdiv(c, bc)
        lower, cutoff = domain
        _messages_v2_forward[tr.cdiv(n, bm), nt](position, cell, neighbors, shifts, counts, message, position, vector, tensor, coefficients, species, pair_lookup, out_s, out_v, out_t, degree, c, neighbors.shape[1], n, coefficients.shape[1], pair_lookup.shape[0], coefficients.shape[1] * 6 * coefficients.shape[3], cutoff, *width, first, lower, False, bm, bc, bs, num_warps=warps, enable_fp_fusion=True)
        ctx.save_for_backward(position, cell, neighbors, shifts, counts, message, vector, tensor, coefficients, species, pair_lookup)
        ctx.options = (cutoff, width, first, lower, bm, bs, bc, nt, warps)
        ctx.set_materialize_grads(False)
        return (out_s, out_v, out_t, degree)

    @staticmethod
    def backward(ctx, gs, gv, gt, gd):
        if torch.is_grad_enabled():
            raise RuntimeError('Rich angular transport supports inference forces only')
        p, cell, neighbors, shifts, counts, m, v, t, coeff, species, pair_lookup = ctx.saved_tensors
        cutoff, width, first, lower, bm, bs, bc, nt, warps = ctx.options
        n, c = (v.shape[0], v.shape[-1])
        gs = gs.contiguous() if gs is not None else p.new_zeros((n, c))
        gv = gv.contiguous() if gv is not None else torch.zeros_like(v)
        gt = gt.contiguous() if gt is not None else torch.zeros_like(t)
        gd = gd.contiguous() if gd is not None else p.new_zeros(n)
        need_node = any(ctx.needs_input_grad[5:8])
        need_cell = ctx.needs_input_grad[1]
        gm = torch.empty_like(m) if need_node else p
        gp = p.new_empty((n, 3, nt))
        gc = p.new_empty((n, 9, nt)) if need_cell else p
        if first:
            _messages_v2_backward_scalar[tr.cdiv(n, bm), nt](p, cell, neighbors, shifts, counts, m, coeff, species, pair_lookup, gs, gv, gt, gd, gm, gp, gc, c, neighbors.shape[1], n, coeff.shape[1], pair_lookup.shape[0], coeff.shape[1] * 6 * coeff.shape[3], cutoff, *width, lower, need_node, need_cell, bm, bc, bs, num_warps=warps, enable_fp_fusion=True)
            gvi = torch.zeros_like(v) if ctx.needs_input_grad[6] else None
            gti = torch.zeros_like(t) if ctx.needs_input_grad[7] else None
        else:
            gvi = torch.empty_like(v) if need_node else p
            gti = torch.empty_like(t) if need_node else p
            _messages_v2_backward_tensor[tr.cdiv(n, bm), nt](p, cell, neighbors, shifts, counts, m, v, t, coeff, species, pair_lookup, gs, gv, gt, gd, gm, gvi, gti, gp, gc, c, neighbors.shape[1], n, coeff.shape[1], pair_lookup.shape[0], coeff.shape[1] * 6 * coeff.shape[3], cutoff, *width, lower, need_node, need_cell, bm, bc, bs, num_warps=warps, enable_fp_fusion=True)
            gvi = gvi if ctx.needs_input_grad[6] else None
            gti = gti if ctx.needs_input_grad[7] else None
        return (gp.sum(-1) if nt > 1 else gp[..., 0], gc.double().sum((0, 2)).reshape(3, 3).to(cell.dtype) if need_cell else None, None, None, None, gm if ctx.needs_input_grad[5] else None, gvi, gti, None, None, None, None, None, None)

def rich_messages(p, cell, view, sender, vector, tensor, bank, width, first, species, pair_lookup):
    """Reduce the three scalar-source paths or all seven paths with their native widths."""
    c = vector.shape[-1]
    coefficients = bank.coefficients
    channels = (3 if first else 7) * c
    if coefficients.shape != (bank.pair_count, bank.intervals, 6, channels):
        raise ValueError("Incompatible radial coefficient bank for the rich interaction")
    if not p.is_cuda or p.dtype != torch.float32 or coefficients.dtype != p.dtype:
        raise TypeError("Rich transport requires CUDA FP32 coordinates and coefficients")
    return _MessagesV2CudaFn.apply(
        p, cell, view.neighbors, view.shifts, view.counts, sender, vector, tensor,
        coefficients, species, pair_lookup, (bank.lower, bank.cutoff), (width, 0., 0., bank.switch == "c3"), first)


@tr.jit
def _terminal_basis(Coeff, r, ch, valid, C: tl.constexpr, I: tl.constexpr,
                    RC: tl.constexpr, WIDTH: tl.constexpr, C3: tl.constexpr, LOWER: tl.constexpr):
    inv: tl.constexpr = I / (RC - LOWER)
    u = tl.minimum(tl.maximum((r - LOWER) * inv, 0.), I)
    ix = tl.minimum(u.to(tl.int32), I - 1)
    x = u - ix
    env, de = _envelope(r, valid, RC, WIDTH, 0., 0., C3)
    a, da = _poly(Coeff, ix, x, ch, C, 3 * C, inv, 0)
    b, db = _poly(Coeff, ix, x, ch, C, 3 * C, inv, 1)
    c, dc = _poly(Coeff, ix, x, ch, C, 3 * C, inv, 2)
    derivative = .25 * env * ((r >= LOWER) & (r < RC))
    return (.25 * a * env, .25 * b * env, .25 * c * env,
            da * derivative + .25 * a * de, db * derivative + .25 * b * de,
            dc * derivative + .25 * c * de)


@tr.jit
def _terminal_states(M, V, T, node, ch, u, v, w, C: tl.constexpr):
    m = node * (3 * C) + ch
    a = tl.load(M + m)
    b = tl.load(M + m + C)
    c = tl.load(M + m + 2 * C)
    vx, vy, vz, t0, t1, t2, t3, t4 = _load_states(V, T, node, ch, C)
    tx, ty, tz = _matvec(t0, t1, t2, t3, t4, u, v, w)
    return a, b, c, vx, vy, vz, tx, ty, tz, vx*u + vy*v + vz*w, tx*u + ty*v + tz*w


@tr.jit
def _project_gradient(radial, ax, ay, az, u, v, w, r):
    du = ax*u + ay*v + az*w
    return radial*u + (ax - u*du)/r, radial*v + (ay - v*du)/r, radial*w + (az - w*du)/r


@tr.jit
def _scalar_rows(P, Cell, NB, Image, Counts, M, V, T, Coeff, Species, Lookup, Out, Degree,
                 N:tl.constexpr, K:tl.constexpr, C:tl.constexpr, I:tl.constexpr, NS:tl.constexpr,
                 RC:tl.constexpr, WIDTH:tl.constexpr, C3:tl.constexpr, LOWER:tl.constexpr, BM:tl.constexpr, BS:tl.constexpr):
    raw = tl.program_id(0)*BM + tl.arange(0,BM)
    # Adjacent lanes visit different neighbors of the same atom.
    lane = tl.arange(0, BM * BS)
    i = tl.minimum(tl.program_id(0) * BM + lane // BS, N - 1)
    ch = tl.arange(0,C)[None,:]
    count = tl.load(Counts+i)
    total = tl.full((BM*BS,C),0.,tl.float32)
    degree = tl.full((BM*BS,),0.,tl.float32)
    for chunk in range(tl.cdiv(tl.max(count, 0), BS)):
        slot = chunk * BS + lane % BS
        j,valid,r,x,y,z,_,_,_ = _geom_bn1(P,Cell,NB,Image,i,slot,count,K)
        pair = _species_pair_id(Species,Lookup,i,j,valid,NS)
        u,v,w = x[:,None],y[:,None],z[:,None]
        f0,f1,f2,_,_,_ = _terminal_basis(Coeff+pair[:,None]*I*6*3*C,r[:,None],ch,
                                         valid[:,None],C,I,RC,WIDTH,C3,LOWER)
        a,b,c,_,_,_,_,_,_,vu,tu = _terminal_states(M,V,T,j[:,None],ch,u,v,w,C)
        env,_ = _envelope(r,valid,RC,WIDTH,0.,0.,C3)
        degree += env
        total += a*f0 + b*f1*vu + c*f2*tu
    tl.store(Out+raw[:,None]*C+ch,_sum_neighbor_lanes(total, BM, BS, C),raw[:,None]<N)
    tl.store(Degree+raw,tl.sum(tl.reshape(degree, (BM, BS)), 1),raw<N)


@tr.jit
def _scalar_rows_vjp(P, Cell, NB, Image, Counts, M, V, T, Coeff, Species, Lookup, G, GD, GP, GC, GM, GV, GT,
                     N:tl.constexpr, K:tl.constexpr, C:tl.constexpr, I:tl.constexpr, NS:tl.constexpr,
                     RC:tl.constexpr, WIDTH:tl.constexpr, C3:tl.constexpr, LOWER:tl.constexpr, BM:tl.constexpr, BS:tl.constexpr, VIRIAL:tl.constexpr):
    raw = tl.program_id(0)*BM + tl.arange(0,BM)
    # Adjacent lanes visit different neighbors of the same atom.
    lane = tl.arange(0, BM * BS)
    i = tl.minimum(tl.program_id(0) * BM + lane // BS, N - 1)
    ch = tl.arange(0,C)[None,:]
    base = i[:,None]*3*C+ch
    ai,bi,ci = tl.load(M+base),tl.load(M+base+C),tl.load(M+base+2*C)
    vx,vy,vz,t0,t1,t2,t3,t4 = _load_states(V,T,i[:,None],ch,C)
    own = tl.load(G+i[:,None]*C+ch)
    gd = tl.load(GD+i)
    count = tl.load(Counts+i)
    zero = tl.full((BM*BS,C),0.,tl.float32)
    g0,g1,g2,gvx,gvy,gvz = zero,zero,zero,zero,zero,zero
    gt0,gt1,gt2,gt3,gt4 = zero,zero,zero,zero,zero
    fx,fy,fz = zero,zero,zero
    if VIRIAL:
        xx,xy,xz,yx,yy,yz,zx,zy,zz = zero,zero,zero,zero,zero,zero,zero,zero,zero
    for chunk in range(tl.cdiv(tl.max(count, 0), BS)):
        slot = chunk * BS + lane % BS
        j,valid,r,x,y,z,sx,sy,sz = _geom_bn1(P,Cell,NB,Image,i,slot,count,K)
        pair = _species_pair_id(Species,Lookup,i,j,valid,NS)
        rr,u,v,w = r[:,None],x[:,None],y[:,None],z[:,None]
        f0,f1,f2,d0,d1,d2 = _terminal_basis(Coeff+pair[:,None]*I*6*3*C,rr,ch,
                                              valid[:,None],C,I,RC,WIDTH,C3,LOWER)
        aj,bj,cj,jvx,jvy,jvz,jtx,jty,jtz,jvu,jtu = _terminal_states(M,V,T,j[:,None],ch,u,v,w,C)
        itx,ity,itz = _matvec(t0,t1,t2,t3,t4,u,v,w)
        ivu = vx*u+vy*v+vz*w
        itu = itx*u+ity*v+itz*w
        other = tl.load(G+j[:,None]*C+ch)
        _,de = _envelope(r,valid,RC,WIDTH,0.,0.,C3)
        # The scalar coordination derivative enters once, independently of the feature channels.
        ddegree = tl.where(ch==0,de[:,None],0.)
        dr = own*(aj*d0 + bj*jvu*d1 + cj*jtu*d2) + gd[:,None]*ddegree
        jv,jt = own*bj*f1, 2.*own*cj*f2
        ax,ay,az = jv*jvx+jt*jtx,jv*jvy+jt*jty,jv*jvz+jt*jtz
        if VIRIAL:
            gx,gy,gz = _project_gradient(dr,ax,ay,az,u,v,w,rr)
            xx += sx[:,None]*gx
            xy += sx[:,None]*gy
            xz += sx[:,None]*gz
            yx += sy[:,None]*gx
            yy += sy[:,None]*gy
            yz += sy[:,None]*gz
            zx += sz[:,None]*gx
            zy += sz[:,None]*gy
            zz += sz[:,None]*gz
        adj0,adj1,adj2 = other*f0,other*f1,other*f2
        iv,it = -adj1*bi,adj2*ci
        rdr = other*(ai*d0 - bi*ivu*d1 + ci*itu*d2) + tl.load(GD+j)[:,None]*ddegree
        dx,dy,dz = _project_gradient(dr+rdr, ax+iv*vx+2.*it*itx,
                                     ay+iv*vy+2.*it*ity, az+iv*vz+2.*it*itz,u,v,w,rr)
        fx -= dx
        fy -= dy
        fz -= dz
        g0 += adj0
        g1 -= adj1*ivu
        g2 += adj2*itu
        gvx += iv*u
        gvy += iv*v
        gvz += iv*w
        q0,q1,q2,q3,q4 = _q(u,v,w)
        gt0 += it*q0
        gt1 += it*q1
        gt2 += it*q2
        gt3 += it*q3
        gt4 += it*q4
    valid_row = raw<N
    base = raw[:,None]*3*C+ch
    mask = valid_row[:,None]
    tl.store(GM+base,_sum_neighbor_lanes(g0, BM, BS, C),mask)
    tl.store(GM+base+C,_sum_neighbor_lanes(g1, BM, BS, C),mask)
    tl.store(GM+base+2*C,_sum_neighbor_lanes(g2, BM, BS, C),mask)
    tl.store(GV+base,_sum_neighbor_lanes(gvx, BM, BS, C),mask)
    tl.store(GV+base+C,_sum_neighbor_lanes(gvy, BM, BS, C),mask)
    tl.store(GV+base+2*C,_sum_neighbor_lanes(gvz, BM, BS, C),mask)
    addr = raw[:,None]*5*C+ch
    tl.store(GT+addr,_sum_neighbor_lanes(gt0, BM, BS, C),mask)
    tl.store(GT+addr+C,_sum_neighbor_lanes(gt1, BM, BS, C),mask)
    tl.store(GT+addr+2*C,_sum_neighbor_lanes(gt2, BM, BS, C),mask)
    tl.store(GT+addr+3*C,_sum_neighbor_lanes(gt3, BM, BS, C),mask)
    tl.store(GT+addr+4*C,_sum_neighbor_lanes(gt4, BM, BS, C),mask)
    tl.store(GP+3*raw,tl.sum(tl.reshape(fx, (BM, BS*C)), 1),valid_row)
    tl.store(GP+3*raw+1,tl.sum(tl.reshape(fy, (BM, BS*C)), 1),valid_row)
    tl.store(GP+3*raw+2,tl.sum(tl.reshape(fz, (BM, BS*C)), 1),valid_row)
    if VIRIAL:
        tl.store(GC+9*raw+0,tl.sum(tl.reshape(xx, (BM, BS*C)), 1),valid_row)
        tl.store(GC+9*raw+1,tl.sum(tl.reshape(xy, (BM, BS*C)), 1),valid_row)
        tl.store(GC+9*raw+2,tl.sum(tl.reshape(xz, (BM, BS*C)), 1),valid_row)
        tl.store(GC+9*raw+3,tl.sum(tl.reshape(yx, (BM, BS*C)), 1),valid_row)
        tl.store(GC+9*raw+4,tl.sum(tl.reshape(yy, (BM, BS*C)), 1),valid_row)
        tl.store(GC+9*raw+5,tl.sum(tl.reshape(yz, (BM, BS*C)), 1),valid_row)
        tl.store(GC+9*raw+6,tl.sum(tl.reshape(zx, (BM, BS*C)), 1),valid_row)
        tl.store(GC+9*raw+7,tl.sum(tl.reshape(zy, (BM, BS*C)), 1),valid_row)
        tl.store(GC+9*raw+8,tl.sum(tl.reshape(zz, (BM, BS*C)), 1),valid_row)


class _ScalarRows(torch.autograd.Function):
    @staticmethod
    def forward(ctx, p, cell, nb, images, counts, m, v, t, coeff, species, lookup, domain, width, c3):
        n, k = nb.shape
        c = v.shape[-1]
        out, degree = p.new_empty((n,c)), p.new_empty(n)
        options = n,k,c,coeff.shape[1],lookup.shape[0],domain[1],width,c3,domain[0],2,4
        _scalar_rows[(tr.cdiv(n,2),)](p,cell,nb,images,counts,m,v,t,coeff,species,lookup,
                                      out,degree,*options,num_warps=2,enable_fp_fusion=False)
        ctx.save_for_backward(p,cell,nb,images,counts,m,v,t,coeff,species,lookup)
        ctx.set_materialize_grads(False)
        ctx.options = options
        return out, degree

    @staticmethod
    def backward(ctx, grad, grad_degree):
        if torch.is_grad_enabled():
            raise RuntimeError("Scalar terminal transport supplies first-order inference derivatives only")
        p,cell,nb,images,counts,m,v,t,coeff,species,lookup = ctx.saved_tensors
        grad = p.new_zeros(len(p), v.shape[-1]) if grad is None else grad.contiguous()
        grad_degree = p.new_zeros(len(p)) if grad_degree is None else grad_degree.contiguous()
        gp,gm,gv,gt = (torch.empty_like(x) for x in (p,m,v,t))
        need_cell = ctx.needs_input_grad[1]
        gc = p.new_empty((len(p),9)) if need_cell else p
        _scalar_rows_vjp[(tr.cdiv(len(p),2),)](p,cell,nb,images,counts,m,v,t,coeff,species,lookup,
            grad,grad_degree,gp,gc,gm,gv,gt,*ctx.options,need_cell,
            num_warps=2,enable_fp_fusion=False)
        stress = gc.double().sum(0).reshape(3,3).to(cell.dtype) if need_cell else None
        return gp,stress,None,None,None,gm,gv,gt,None,None,None,None,None,None


def scalar_terminal_messages(p, cell, view, sender, vector, tensor, bank, width, species, pair_lookup):
    """Reduce the native scalar, vector-dot and tensor-quadratic channels."""
    channels = vector.shape[-1]
    if sender.shape != (len(p), 3 * channels) or bank.coefficients.shape[-1] != 3 * channels:
        raise ValueError("The scalar terminal requires three radial and sender channels per angular channel")
    return _ScalarRows.apply(p, cell, view.neighbors, view.shifts, view.counts,
        sender, vector, tensor, bank.coefficients, species, pair_lookup, (bank.lower, bank.cutoff), width, bank.switch == "c3")
