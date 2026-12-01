"""Tiled isolated Gaussian multipoles and Becke-Johnson dispersion."""
import torch
import triton
import triton.language as tl


@triton.jit
def _boys_b0_b4(r2_safe, inv_sig, inv_sig2, NEED_B12: tl.constexpr, NEED_B3: tl.constexpr, NEED_B4: tl.constexpr):
    SQRT_2_OVER_PI: tl.constexpr = 0.7978845608028654
    INV_SQRT2: tl.constexpr = 0.7071067811865475
    SERIES_T: tl.constexpr = 0.25

    a = SQRT_2_OVER_PI * inv_sig
    t = 0.5 * r2_safe * inv_sig2
    stable = t <= SERIES_T
    tm = tl.where(stable, t, 0.0)

    # Regular branch (safe rr2 = 1.0 when stable)
    rr2 = tl.where(stable, 1.0, r2_safe)
    inv_r2 = 1.0 / rr2
    r = tl.sqrt(rr2)
    exp_t = tl.exp(-tl.where(stable, 0.0, t))
    b0_reg = tl.extra.cuda.libdevice.erf(r * (inv_sig * INV_SQRT2)) / r

    # 8-term Horner Maclaurin series for B0 (error < 1e-13 at t <= 0.25)
    p0 = -1.0 / 75600.0
    p0 = (1.0 / 9360.0) + tm * p0
    p0 = (-1.0 / 1320.0) + tm * p0
    p0 = (1.0 / 216.0) + tm * p0
    p0 = (-1.0 / 42.0) + tm * p0
    p0 = (1.0 / 10.0) + tm * p0
    p0 = (-1.0 / 3.0) + tm * p0
    p0 = 1.0 + tm * p0
    b0 = tl.where(stable, a * p0, b0_reg)

    b1 = tl.zeros_like(b0)
    b2 = tl.zeros_like(b0)
    b3 = tl.zeros_like(b0)
    b4 = tl.zeros_like(b0)

    if (NEED_B12 or NEED_B3) or NEED_B4:
        b1_reg = (b0_reg - a * exp_t) * inv_r2
        p1 = -1.0 / 85680.0
        p1 = (1.0 / 10800.0) + tm * p1
        p1 = (-1.0 / 1560.0) + tm * p1
        p1 = (1.0 / 264.0) + tm * p1
        p1 = (-1.0 / 54.0) + tm * p1
        p1 = (1.0 / 14.0) + tm * p1
        p1 = (-1.0 / 5.0) + tm * p1
        p1 = (1.0 / 3.0) + tm * p1
        a1 = a * inv_sig2
        b1 = tl.where(stable, a1 * p1, b1_reg)

        b2_reg = (3.0 * b1_reg - a1 * exp_t) * inv_r2
        p2 = -1.0 / 95760.0
        p2 = (1.0 / 12240.0) + tm * p2
        p2 = (-1.0 / 1800.0) + tm * p2
        p2 = (1.0 / 312.0) + tm * p2
        p2 = (-1.0 / 66.0) + tm * p2
        p2 = (1.0 / 18.0) + tm * p2
        p2 = (-1.0 / 7.0) + tm * p2
        p2 = (1.0 / 5.0) + tm * p2
        a2 = a1 * inv_sig2
        b2 = tl.where(stable, a2 * p2, b2_reg)

        if NEED_B3 or NEED_B4:
            b3_reg = (5.0 * b2_reg - a2 * exp_t) * inv_r2
            p3 = -1.0 / 105840.0
            p3 = (1.0 / 13680.0) + tm * p3
            p3 = (-1.0 / 2040.0) + tm * p3
            p3 = (1.0 / 360.0) + tm * p3
            p3 = (-1.0 / 78.0) + tm * p3
            p3 = (1.0 / 22.0) + tm * p3
            p3 = (-1.0 / 9.0) + tm * p3
            p3 = (1.0 / 7.0) + tm * p3
            a3 = a2 * inv_sig2
            b3 = tl.where(stable, a3 * p3, b3_reg)

            if NEED_B4:
                b4_reg = (7.0 * b3_reg - a3 * exp_t) * inv_r2
                p4 = -1.0 / 115920.0
                p4 = (1.0 / 15120.0) + tm * p4
                p4 = (-1.0 / 2280.0) + tm * p4
                p4 = (1.0 / 408.0) + tm * p4
                p4 = (-1.0 / 90.0) + tm * p4
                p4 = (1.0 / 26.0) + tm * p4
                p4 = (-1.0 / 11.0) + tm * p4
                p4 = (1.0 / 9.0) + tm * p4
                a4 = a3 * inv_sig2
                b4 = tl.where(stable, a4 * p4, b4_reg)

    return b0, b1, b2, b3, b4


@triton.jit
def _iso_pairs_fwd_kernel(
    pos_ptr, q_ptr, b6_ptr, mu_ptr, s6_ptr, out_ptr,
    tile_g_ptr, tile_i0_ptr, tile_i1_ptr, tile_j0_ptr, tile_j1_ptr,
    inv_sig, inv_sig2, r0_pow6, floor_sq,
    HAS_B6: tl.constexpr,
    HAS_MU: tl.constexpr,
    BLOCK_I: tl.constexpr,
    BLOCK_J: tl.constexpr,
):
    tid = tl.program_id(0)
    i0 = tl.load(tile_i0_ptr + tid)
    i1 = tl.load(tile_i1_ptr + tid)
    if i0 >= i1:
        return
    g = tl.load(tile_g_ptr + tid).to(tl.int64)
    j0 = tl.load(tile_j0_ptr + tid)
    j1 = tl.load(tile_j1_ptr + tid)

    K_COUL: tl.constexpr = 14.39964547842567
    s6 = tl.load(s6_ptr) if HAS_B6 else 0.0

    ri = i0 + tl.arange(0, BLOCK_I)
    mi = ri < i1
    ri64 = ri.to(tl.int64)

    pxi = tl.load(pos_ptr + ri64 * 3 + 0, mask=mi, other=0.0)
    pyi = tl.load(pos_ptr + ri64 * 3 + 1, mask=mi, other=0.0)
    pzi = tl.load(pos_ptr + ri64 * 3 + 2, mask=mi, other=0.0)
    qi = tl.load(q_ptr + ri64, mask=mi, other=0.0)
    b6i = tl.load(b6_ptr + ri64, mask=mi, other=0.0) if HAS_B6 else tl.zeros((BLOCK_I,), dtype=tl.float32)
    mxi = tl.load(mu_ptr + ri64 * 3 + 0, mask=mi, other=0.0) if HAS_MU else tl.zeros((BLOCK_I,), dtype=tl.float32)
    myi = tl.load(mu_ptr + ri64 * 3 + 1, mask=mi, other=0.0) if HAS_MU else tl.zeros((BLOCK_I,), dtype=tl.float32)
    mzi = tl.load(mu_ptr + ri64 * 3 + 2, mask=mi, other=0.0) if HAS_MU else tl.zeros((BLOCK_I,), dtype=tl.float32)

    e_atom_acc = tl.zeros((BLOCK_I,), dtype=tl.float64)

    for jb in range(j0, j1, BLOCK_J):
        rj = jb + tl.arange(0, BLOCK_J)
        mj = rj < j1
        rj64 = rj.to(tl.int64)
        pair_mask = mi[:, None] & mj[None, :] & (ri[:, None] != rj[None, :])

        pxj = tl.load(pos_ptr + rj64 * 3 + 0, mask=mj, other=0.0)
        pyj = tl.load(pos_ptr + rj64 * 3 + 1, mask=mj, other=0.0)
        pzj = tl.load(pos_ptr + rj64 * 3 + 2, mask=mj, other=0.0)
        qj = tl.load(q_ptr + rj64, mask=mj, other=0.0)

        dx = pxi[:, None] - pxj[None, :]
        dy = pyi[:, None] - pyj[None, :]
        dz = pzi[:, None] - pzj[None, :]
        r2 = dx * dx + dy * dy + dz * dz
        r2_safe = tl.where(pair_mask, tl.maximum(r2, floor_sq), 1.0)

        b0, b1, b2, _, _ = _boys_b0_b4(r2_safe, inv_sig, inv_sig2, NEED_B12=HAS_MU, NEED_B3=False, NEED_B4=False)
        qq = qi[:, None] * qj[None, :]
        if HAS_MU:
            mxj = tl.load(mu_ptr + rj64 * 3 + 0, mask=mj, other=0.0)
            myj = tl.load(mu_ptr + rj64 * 3 + 1, mask=mj, other=0.0)
            mzj = tl.load(mu_ptr + rj64 * 3 + 2, mask=mj, other=0.0)
            pi_d = mxi[:, None] * dx + myi[:, None] * dy + mzi[:, None] * dz
            pj_d = mxj[None, :] * dx + myj[None, :] * dy + mzj[None, :] * dz
            m_ij = mxi[:, None] * mxj[None, :] + myi[:, None] * myj[None, :] + mzi[:, None] * mzj[None, :]
            e_mat = K_COUL * (
                qq * b0
                + (qi[:, None] * pj_d - qj[None, :] * pi_d) * b1
                + (m_ij * b1 - pi_d * pj_d * b2)
            )
        else:
            e_mat = K_COUL * (qq * b0)

        if HAS_B6:
            b6j = tl.load(b6_ptr + rj64, mask=mj, other=0.0)
            r6 = r2_safe * r2_safe * r2_safe
            e_mat = e_mat - s6 * (b6i[:, None] * b6j[None, :]) / (r6 + r0_pow6)

        e_row = tl.sum(tl.where(pair_mask, e_mat, 0.0), axis=1).to(tl.float64)
        e_atom_acc += 0.5 * e_row

    tile_sum = tl.sum(tl.where(mi, e_atom_acc, 0.0), axis=0)
    tl.atomic_add(out_ptr + g, tile_sum)


@triton.jit
def _iso_pairs_bwd1_kernel(
    ge_ptr, pos_ptr, q_ptr, b6_ptr, mu_ptr, s6_ptr,
    g_pos_ptr, g_q_ptr, g_b6_ptr, g_mu_ptr, g_s6_ptr,
    tile_g_ptr, tile_i0_ptr, tile_i1_ptr, tile_j0_ptr, tile_j1_ptr,
    inv_sig, inv_sig2, r0_pow6, floor_sq,
    HAS_B6: tl.constexpr,
    HAS_MU: tl.constexpr,
    NEED_GS6: tl.constexpr,
    BLOCK_I: tl.constexpr,
    BLOCK_J: tl.constexpr,
):
    tid = tl.program_id(0)
    i0 = tl.load(tile_i0_ptr + tid)
    i1 = tl.load(tile_i1_ptr + tid)
    if i0 >= i1:
        return
    g = tl.load(tile_g_ptr + tid).to(tl.int64)
    j0 = tl.load(tile_j0_ptr + tid)
    j1 = tl.load(tile_j1_ptr + tid)

    K_COUL: tl.constexpr = 14.39964547842567
    ge = tl.load(ge_ptr + g).to(tl.float32)
    s6 = tl.load(s6_ptr) if HAS_B6 else 0.0

    ri = i0 + tl.arange(0, BLOCK_I)
    mi = ri < i1
    ri64 = ri.to(tl.int64)

    pxi = tl.load(pos_ptr + ri64 * 3 + 0, mask=mi, other=0.0)
    pyi = tl.load(pos_ptr + ri64 * 3 + 1, mask=mi, other=0.0)
    pzi = tl.load(pos_ptr + ri64 * 3 + 2, mask=mi, other=0.0)
    qi = tl.load(q_ptr + ri64, mask=mi, other=0.0)
    b6i = tl.load(b6_ptr + ri64, mask=mi, other=0.0) if HAS_B6 else tl.zeros((BLOCK_I,), dtype=tl.float32)
    mxi = tl.load(mu_ptr + ri64 * 3 + 0, mask=mi, other=0.0) if HAS_MU else tl.zeros((BLOCK_I,), dtype=tl.float32)
    myi = tl.load(mu_ptr + ri64 * 3 + 1, mask=mi, other=0.0) if HAS_MU else tl.zeros((BLOCK_I,), dtype=tl.float32)
    mzi = tl.load(mu_ptr + ri64 * 3 + 2, mask=mi, other=0.0) if HAS_MU else tl.zeros((BLOCK_I,), dtype=tl.float32)

    gpx = tl.zeros((BLOCK_I,), dtype=tl.float32)
    gpy = tl.zeros((BLOCK_I,), dtype=tl.float32)
    gpz = tl.zeros((BLOCK_I,), dtype=tl.float32)
    gq = tl.zeros((BLOCK_I,), dtype=tl.float32)
    gb6 = tl.zeros((BLOCK_I,), dtype=tl.float32)
    gmx = tl.zeros((BLOCK_I,), dtype=tl.float32)
    gmy = tl.zeros((BLOCK_I,), dtype=tl.float32)
    gmz = tl.zeros((BLOCK_I,), dtype=tl.float32)
    gs6_acc = tl.zeros((BLOCK_I,), dtype=tl.float32)

    for jb in range(j0, j1, BLOCK_J):
        rj = jb + tl.arange(0, BLOCK_J)
        mj = rj < j1
        rj64 = rj.to(tl.int64)
        pair_mask = mi[:, None] & mj[None, :] & (ri[:, None] != rj[None, :])

        pxj = tl.load(pos_ptr + rj64 * 3 + 0, mask=mj, other=0.0)
        pyj = tl.load(pos_ptr + rj64 * 3 + 1, mask=mj, other=0.0)
        pzj = tl.load(pos_ptr + rj64 * 3 + 2, mask=mj, other=0.0)
        qj = tl.load(q_ptr + rj64, mask=mj, other=0.0)

        dx = pxi[:, None] - pxj[None, :]
        dy = pyi[:, None] - pyj[None, :]
        dz = pzi[:, None] - pzj[None, :]
        r2 = dx * dx + dy * dy + dz * dz
        unclamped = pair_mask & (r2 >= floor_sq)
        r2_safe = tl.where(pair_mask, tl.maximum(r2, floor_sq), 1.0)

        b0, b1, b2, b3, _ = _boys_b0_b4(r2_safe, inv_sig, inv_sig2, NEED_B12=True, NEED_B3=HAS_MU, NEED_B4=False)
        qq = qi[:, None] * qj[None, :]

        if HAS_MU:
            mxj = tl.load(mu_ptr + rj64 * 3 + 0, mask=mj, other=0.0)
            myj = tl.load(mu_ptr + rj64 * 3 + 1, mask=mj, other=0.0)
            mzj = tl.load(mu_ptr + rj64 * 3 + 2, mask=mj, other=0.0)
            pi_d = mxi[:, None] * dx + myi[:, None] * dy + mzi[:, None] * dz
            pj_d = mxj[None, :] * dx + myj[None, :] * dy + mzj[None, :] * dz
            m_ij = mxi[:, None] * mxj[None, :] + myi[:, None] * myj[None, :] + mzi[:, None] * mzj[None, :]

            gq_ij = K_COUL * (qj[None, :] * b0 + pj_d * b1)
            c_mi = K_COUL * (-qj[None, :] * b1 - pj_d * b2)
            c_mj = K_COUL * (qi[:, None] * b1 - pi_d * b2)
            rad_coul = -K_COUL * (qq * b1 + (qi[:, None] * pj_d - qj[None, :] * pi_d + m_ij) * b2 - pi_d * pj_d * b3)
            rad_coul = tl.where(unclamped, rad_coul, 0.0)

            gmx += tl.sum(tl.where(pair_mask, c_mi * dx + (K_COUL * b1) * mxj[None, :], 0.0), axis=1)
            gmy += tl.sum(tl.where(pair_mask, c_mi * dy + (K_COUL * b1) * myj[None, :], 0.0), axis=1)
            gmz += tl.sum(tl.where(pair_mask, c_mi * dz + (K_COUL * b1) * mzj[None, :], 0.0), axis=1)

            gpx_c = rad_coul * dx + c_mi * mxi[:, None] + c_mj * mxj[None, :]
            gpy_c = rad_coul * dy + c_mi * myi[:, None] + c_mj * myj[None, :]
            gpz_c = rad_coul * dz + c_mi * mzi[:, None] + c_mj * mzj[None, :]
        else:
            gq_ij = K_COUL * (qj[None, :] * b0)
            rad_coul = tl.where(unclamped, -K_COUL * qq * b1, 0.0)
            gpx_c = rad_coul * dx
            gpy_c = rad_coul * dy
            gpz_c = rad_coul * dz

        gq += tl.sum(tl.where(pair_mask, gq_ij, 0.0), axis=1)

        if HAS_B6:
            b6j = tl.load(b6_ptr + rj64, mask=mj, other=0.0)
            r4 = r2_safe * r2_safe
            r6 = r4 * r2_safe
            w = 1.0 / (r6 + r0_pow6)
            bb = b6i[:, None] * b6j[None, :]
            gb6 += tl.sum(tl.where(pair_mask, -s6 * b6j[None, :] * w, 0.0), axis=1)
            if NEED_GS6:
                gs6_acc += tl.sum(tl.where(pair_mask, -0.5 * bb * w, 0.0), axis=1)
            rad_disp = tl.where(unclamped, 6.0 * s6 * bb * r4 * (w * w), 0.0)
            gpx_c = gpx_c + rad_disp * dx
            gpy_c = gpy_c + rad_disp * dy
            gpz_c = gpz_c + rad_disp * dz

        gpx += tl.sum(tl.where(pair_mask, gpx_c, 0.0), axis=1)
        gpy += tl.sum(tl.where(pair_mask, gpy_c, 0.0), axis=1)
        gpz += tl.sum(tl.where(pair_mask, gpz_c, 0.0), axis=1)

    tl.store(g_pos_ptr + ri64 * 3 + 0, ge * gpx, mask=mi)
    tl.store(g_pos_ptr + ri64 * 3 + 1, ge * gpy, mask=mi)
    tl.store(g_pos_ptr + ri64 * 3 + 2, ge * gpz, mask=mi)
    tl.store(g_q_ptr + ri64, ge * gq, mask=mi)
    if HAS_B6:
        tl.store(g_b6_ptr + ri64, ge * gb6, mask=mi)
        if NEED_GS6:
            tl.atomic_add(g_s6_ptr, ge * tl.sum(tl.where(mi, gs6_acc, 0.0), axis=0))
    if HAS_MU:
        tl.store(g_mu_ptr + ri64 * 3 + 0, ge * gmx, mask=mi)
        tl.store(g_mu_ptr + ri64 * 3 + 1, ge * gmy, mask=mi)
        tl.store(g_mu_ptr + ri64 * 3 + 2, ge * gmz, mask=mi)


class _IsolatedAllPairs(torch.autograd.Function):
    @staticmethod
    def forward(ctx, pos, q, b6, mu, s6, tiles, sigma, r0_pow6, floor_sq):
        tile_g, tile_i0, tile_i1, tile_j0, tile_j1 = tiles
        max_tiles = len(tile_g)
        has_b6 = b6 is not None and s6 is not None
        has_mu = mu is not None
        inv_sig = 1.0 / sigma
        inv_sig2 = inv_sig * inv_sig
        out = torch.zeros((1,), dtype=torch.float64, device=pos.device)
        if max_tiles > 0 and pos.shape[0] > 0:
            dummy = pos.contiguous()
            _iso_pairs_fwd_kernel[(max_tiles,)](
                pos.contiguous(), q.contiguous(),
                b6.contiguous() if has_b6 else dummy,
                mu.contiguous() if has_mu else dummy,
                s6.contiguous() if has_b6 else dummy,
                out,
                tile_g, tile_i0, tile_i1, tile_j0, tile_j1,
                inv_sig, inv_sig2, float(r0_pow6), float(floor_sq),
                HAS_B6=has_b6, HAS_MU=has_mu,
                BLOCK_I=32, BLOCK_J=64, num_warps=4,
            )
        ctx.save_for_backward(pos, q, b6, mu, s6, tile_g, tile_i0, tile_i1, tile_j0, tile_j1)
        ctx.meta = (max_tiles, inv_sig, inv_sig2, float(r0_pow6), float(floor_sq))
        return out

    @staticmethod
    def backward(ctx, ge):
        if torch.is_grad_enabled():
            raise RuntimeError("Isolated electrostatics supplies first-order inference derivatives only")
        pos, q, b6, mu, s6, tile_g, tile_i0, tile_i1, tile_j0, tile_j1 = ctx.saved_tensors
        max_tiles, inv_sig, inv_sig2, r0_pow6, floor_sq = ctx.meta
        has_b6 = b6 is not None and s6 is not None
        has_mu = mu is not None
        g_pos = torch.empty_like(pos)
        g_q = torch.empty_like(q)
        g_b6 = torch.empty_like(b6) if has_b6 else None
        g_mu = torch.empty_like(mu) if has_mu else None
        g_s6 = torch.zeros_like(s6) if has_b6 else None

        if max_tiles > 0 and pos.shape[0] > 0:
            dummy = pos.contiguous()
            _iso_pairs_bwd1_kernel[(max_tiles,)](
                ge.contiguous(), pos.contiguous(), q.contiguous(),
                b6.contiguous() if has_b6 else dummy,
                mu.contiguous() if has_mu else dummy,
                s6.contiguous() if has_b6 else dummy,
                g_pos, g_q,
                g_b6 if has_b6 else dummy,
                g_mu if has_mu else dummy,
                g_s6 if has_b6 else dummy,
                tile_g, tile_i0, tile_i1, tile_j0, tile_j1,
                inv_sig, inv_sig2, r0_pow6, floor_sq,
                HAS_B6=has_b6, HAS_MU=has_mu, NEED_GS6=False,
                BLOCK_I=32, BLOCK_J=64, num_warps=4,
            )
        return g_pos, g_q, g_b6, g_mu, g_s6, None, None, None, None
