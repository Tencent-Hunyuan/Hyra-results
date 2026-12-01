"""Forward and position-adjoint SO(2) operators for fixed flagship inference."""
import triton
import triton.language as tl


@triton.jit
def _so2_pack_mod_fwd_kernel(
    xe_ptr, rad_ptr, dsts_ptr, dst_ptr,
    p0_ptr, p1_ptr, p2_ptr,
    E,
    C: tl.constexpr,
    N0: tl.constexpr,
    N1: tl.constexpr,
    N2: tl.constexpr,
    N_KEPT: tl.constexpr,
    N_RAD: tl.constexpr,
    BLOCK_E: tl.constexpr,
    BLOCK_C: tl.constexpr,
):
    pid = tl.program_id(0)
    e_offs = pid * BLOCK_E + tl.arange(0, BLOCK_E)
    e_mask = e_offs < E
    e64 = e_offs.to(tl.int64)
    c_offs = tl.arange(0, BLOCK_C)
    c_mask = c_offs < C
    mask = e_mask[:, None] & c_mask[None, :]

    dst = tl.load(dst_ptr + e64, mask=e_mask, other=0).to(tl.int64)
    d_val = tl.load(dsts_ptr + dst[:, None] * C + c_offs[None, :], mask=mask, other=0.0)

    xe_base = e64[:, None] * (N_KEPT * C) + c_offs[None, :]
    rad_base = e64[:, None] * (N_RAD * C) + c_offs[None, :]
    p0_base = e64[:, None] * (N0 * C) + c_offs[None, :]

    # m = 0, l = 0 (with receiver injection: (xe[:, 0] + dst_s[dst] * rad[:, 0]) * rad[:, 1])
    x0 = tl.load(xe_ptr + xe_base + 0 * C, mask=mask, other=0.0)
    r_inj = tl.load(rad_ptr + rad_base + 0 * C, mask=mask, other=0.0)
    r0 = tl.load(rad_ptr + rad_base + 1 * C, mask=mask, other=0.0)
    tl.store(p0_ptr + p0_base + 0 * C, (x0 + d_val * r_inj) * r0, mask=mask)

    # m = 0, l = 1..N0-1
    for l in tl.static_range(1, N0):
        xl = tl.load(xe_ptr + xe_base + l * C, mask=mask, other=0.0)
        rl = tl.load(rad_ptr + rad_base + (1 + l) * C, mask=mask, other=0.0)
        tl.store(p0_ptr + p0_base + l * C, xl * rl, mask=mask)

    # m = 1 (+1 in [0:E], -1 in [E:2E])
    p1_p_base = e64[:, None] * (N1 * C) + c_offs[None, :]
    p1_m_base = (e64 + E)[:, None] * (N1 * C) + c_offs[None, :]
    for i in tl.static_range(0, N1):
        r1 = tl.load(rad_ptr + rad_base + (1 + N0 + i) * C, mask=mask, other=0.0)
        xp = tl.load(xe_ptr + xe_base + (N0 + i) * C, mask=mask, other=0.0)
        xm = tl.load(xe_ptr + xe_base + (N0 + N1 + i) * C, mask=mask, other=0.0)
        tl.store(p1_ptr + p1_p_base + i * C, xp * r1, mask=mask)
        tl.store(p1_ptr + p1_m_base + i * C, xm * r1, mask=mask)

    # m = 2 (+2 in [0:E], -2 in [E:2E])
    p2_p_base = e64[:, None] * (N2 * C) + c_offs[None, :]
    p2_m_base = (e64 + E)[:, None] * (N2 * C) + c_offs[None, :]
    off_m2 = N0 + 2 * N1
    rad_m2 = 1 + N0 + N1
    for i in tl.static_range(0, N2):
        r2 = tl.load(rad_ptr + rad_base + (rad_m2 + i) * C, mask=mask, other=0.0)
        xp = tl.load(xe_ptr + xe_base + (off_m2 + i) * C, mask=mask, other=0.0)
        xm = tl.load(xe_ptr + xe_base + (off_m2 + N2 + i) * C, mask=mask, other=0.0)
        tl.store(p2_ptr + p2_p_base + i * C, xp * r2, mask=mask)
        tl.store(p2_ptr + p2_m_base + i * C, xm * r2, mask=mask)


@triton.jit
def _so2_pack_mod_bwd1_kernel(
    gp0_ptr, gp1_ptr, gp2_ptr,
    xe_ptr, rad_ptr, dsts_ptr, dst_ptr,
    gxe_ptr, grad_ptr, gdsts_ptr,
    E,
    C: tl.constexpr,
    N0: tl.constexpr,
    N1: tl.constexpr,
    N2: tl.constexpr,
    N_KEPT: tl.constexpr,
    N_RAD: tl.constexpr,
    BLOCK_E: tl.constexpr,
    BLOCK_C: tl.constexpr,
):
    pid = tl.program_id(0)
    e_offs = pid * BLOCK_E + tl.arange(0, BLOCK_E)
    e_mask = e_offs < E
    e64 = e_offs.to(tl.int64)
    c_offs = tl.arange(0, BLOCK_C)
    c_mask = c_offs < C
    mask = e_mask[:, None] & c_mask[None, :]

    dst = tl.load(dst_ptr + e64, mask=e_mask, other=0).to(tl.int64)
    d_val = tl.load(dsts_ptr + dst[:, None] * C + c_offs[None, :], mask=mask, other=0.0)

    xe_base = e64[:, None] * (N_KEPT * C) + c_offs[None, :]
    rad_base = e64[:, None] * (N_RAD * C) + c_offs[None, :]
    p0_base = e64[:, None] * (N0 * C) + c_offs[None, :]

    # m = 0, l = 0
    g0 = tl.load(gp0_ptr + p0_base + 0 * C, mask=mask, other=0.0)
    x0 = tl.load(xe_ptr + xe_base + 0 * C, mask=mask, other=0.0)
    r_inj = tl.load(rad_ptr + rad_base + 0 * C, mask=mask, other=0.0)
    r0 = tl.load(rad_ptr + rad_base + 1 * C, mask=mask, other=0.0)

    tl.store(gxe_ptr + xe_base + 0 * C, g0 * r0, mask=mask)
    tl.store(grad_ptr + rad_base + 0 * C, g0 * d_val * r0, mask=mask)
    tl.store(grad_ptr + rad_base + 1 * C, g0 * (x0 + d_val * r_inj), mask=mask)
    tl.atomic_add(gdsts_ptr + dst[:, None] * C + c_offs[None, :], g0 * r_inj * r0, mask=mask)

    # m = 0, l = 1..N0-1
    for l in tl.static_range(1, N0):
        gl = tl.load(gp0_ptr + p0_base + l * C, mask=mask, other=0.0)
        xl = tl.load(xe_ptr + xe_base + l * C, mask=mask, other=0.0)
        rl = tl.load(rad_ptr + rad_base + (1 + l) * C, mask=mask, other=0.0)
        tl.store(gxe_ptr + xe_base + l * C, gl * rl, mask=mask)
        tl.store(grad_ptr + rad_base + (1 + l) * C, gl * xl, mask=mask)

    # m = 1
    p1_p_base = e64[:, None] * (N1 * C) + c_offs[None, :]
    p1_m_base = (e64 + E)[:, None] * (N1 * C) + c_offs[None, :]
    for i in tl.static_range(0, N1):
        gp = tl.load(gp1_ptr + p1_p_base + i * C, mask=mask, other=0.0)
        gm = tl.load(gp1_ptr + p1_m_base + i * C, mask=mask, other=0.0)
        r1 = tl.load(rad_ptr + rad_base + (1 + N0 + i) * C, mask=mask, other=0.0)
        xp = tl.load(xe_ptr + xe_base + (N0 + i) * C, mask=mask, other=0.0)
        xm = tl.load(xe_ptr + xe_base + (N0 + N1 + i) * C, mask=mask, other=0.0)
        tl.store(gxe_ptr + xe_base + (N0 + i) * C, gp * r1, mask=mask)
        tl.store(gxe_ptr + xe_base + (N0 + N1 + i) * C, gm * r1, mask=mask)
        tl.store(grad_ptr + rad_base + (1 + N0 + i) * C, gp * xp + gm * xm, mask=mask)

    # m = 2
    p2_p_base = e64[:, None] * (N2 * C) + c_offs[None, :]
    p2_m_base = (e64 + E)[:, None] * (N2 * C) + c_offs[None, :]
    off_m2 = N0 + 2 * N1
    rad_m2 = 1 + N0 + N1
    for i in tl.static_range(0, N2):
        gp = tl.load(gp2_ptr + p2_p_base + i * C, mask=mask, other=0.0)
        gm = tl.load(gp2_ptr + p2_m_base + i * C, mask=mask, other=0.0)
        r2 = tl.load(rad_ptr + rad_base + (rad_m2 + i) * C, mask=mask, other=0.0)
        xp = tl.load(xe_ptr + xe_base + (off_m2 + i) * C, mask=mask, other=0.0)
        xm = tl.load(xe_ptr + xe_base + (off_m2 + N2 + i) * C, mask=mask, other=0.0)
        tl.store(gxe_ptr + xe_base + (off_m2 + i) * C, gp * r2, mask=mask)
        tl.store(gxe_ptr + xe_base + (off_m2 + N2 + i) * C, gm * r2, mask=mask)
        tl.store(grad_ptr + rad_base + (rad_m2 + i) * C, gp * xp + gm * xm, mask=mask)


@triton.jit
def _so2_unpack_bias_env_fwd_kernel(
    y0_ptr, y1_ptr, y2_ptr, b0_ptr, env_ptr, ye_ptr,
    E,
    C: tl.constexpr,
    N0: tl.constexpr,
    N1: tl.constexpr,
    N2: tl.constexpr,
    N_KEPT: tl.constexpr,
    SCALE: tl.constexpr,
    BLOCK_E: tl.constexpr,
    BLOCK_C: tl.constexpr,
):
    pid = tl.program_id(0)
    e_offs = pid * BLOCK_E + tl.arange(0, BLOCK_E)
    e_mask = e_offs < E
    e64 = e_offs.to(tl.int64)
    c_offs = tl.arange(0, BLOCK_C)
    c_mask = c_offs < C
    mask = e_mask[:, None] & c_mask[None, :]

    s = (tl.load(env_ptr + e64, mask=e_mask, other=0.0) * SCALE)[:, None]
    b0 = tl.load(b0_ptr + c_offs, mask=c_mask, other=0.0)[None, :]

    ye_base = e64[:, None] * (N_KEPT * C) + c_offs[None, :]
    y0_base = e64[:, None] * (N0 * C) + c_offs[None, :]

    v0 = tl.load(y0_ptr + y0_base + 0 * C, mask=mask, other=0.0)
    tl.store(ye_ptr + ye_base + 0 * C, (v0 + b0) * s, mask=mask)
    for l in tl.static_range(1, N0):
        vl = tl.load(y0_ptr + y0_base + l * C, mask=mask, other=0.0)
        tl.store(ye_ptr + ye_base + l * C, vl * s, mask=mask)

    y1_p_base = e64[:, None] * (N1 * C) + c_offs[None, :]
    y1_m_base = (e64 + E)[:, None] * (N1 * C) + c_offs[None, :]
    for i in tl.static_range(0, N1):
        vp = tl.load(y1_ptr + y1_p_base + i * C, mask=mask, other=0.0)
        vm = tl.load(y1_ptr + y1_m_base + i * C, mask=mask, other=0.0)
        tl.store(ye_ptr + ye_base + (N0 + i) * C, vp * s, mask=mask)
        tl.store(ye_ptr + ye_base + (N0 + N1 + i) * C, vm * s, mask=mask)

    y2_p_base = e64[:, None] * (N2 * C) + c_offs[None, :]
    y2_m_base = (e64 + E)[:, None] * (N2 * C) + c_offs[None, :]
    off_m2 = N0 + 2 * N1
    for i in tl.static_range(0, N2):
        vp = tl.load(y2_ptr + y2_p_base + i * C, mask=mask, other=0.0)
        vm = tl.load(y2_ptr + y2_m_base + i * C, mask=mask, other=0.0)
        tl.store(ye_ptr + ye_base + (off_m2 + i) * C, vp * s, mask=mask)
        tl.store(ye_ptr + ye_base + (off_m2 + N2 + i) * C, vm * s, mask=mask)


@triton.jit
def _add_gather2_silu_fwd_kernel(
    r0_ptr, rd_ptr, rs_ptr, dst_ptr, src_ptr, out_ptr, z_ptr,
    E, C: tl.constexpr, BLOCK_E: tl.constexpr, BLOCK_C: tl.constexpr,
):
    pid = tl.program_id(0)
    e_offs = pid * BLOCK_E + tl.arange(0, BLOCK_E)
    e_mask = e_offs < E
    e64 = e_offs.to(tl.int64)
    c_offs = tl.arange(0, BLOCK_C)
    c_mask = c_offs < C
    mask = e_mask[:, None] & c_mask[None, :]

    dst = tl.load(dst_ptr + e64, mask=e_mask, other=0).to(tl.int64)
    src = tl.load(src_ptr + e64, mask=e_mask, other=0).to(tl.int64)
    r0 = tl.load(r0_ptr + e64[:, None] * C + c_offs[None, :], mask=mask, other=0.0)
    rd = tl.load(rd_ptr + dst[:, None] * C + c_offs[None, :], mask=mask, other=0.0)
    rs = tl.load(rs_ptr + src[:, None] * C + c_offs[None, :], mask=mask, other=0.0)
    z = r0 + rd + rs
    sig = tl.sigmoid(z)
    tl.store(z_ptr + e64[:, None] * C + c_offs[None, :], z, mask=mask)
    tl.store(out_ptr + e64[:, None] * C + c_offs[None, :], z * sig, mask=mask)


@triton.jit
def _add_gather2_silu_bwd1_kernel(
    gout_ptr, z_ptr, dst_ptr, src_ptr,
    gr0_ptr, grd_ptr, grs_ptr,
    E, C: tl.constexpr, BLOCK_E: tl.constexpr, BLOCK_C: tl.constexpr,
):
    pid = tl.program_id(0)
    e_offs = pid * BLOCK_E + tl.arange(0, BLOCK_E)
    e_mask = e_offs < E
    e64 = e_offs.to(tl.int64)
    c_offs = tl.arange(0, BLOCK_C)
    c_mask = c_offs < C
    mask = e_mask[:, None] & c_mask[None, :]

    dst = tl.load(dst_ptr + e64, mask=e_mask, other=0).to(tl.int64)
    src = tl.load(src_ptr + e64, mask=e_mask, other=0).to(tl.int64)
    gout = tl.load(gout_ptr + e64[:, None] * C + c_offs[None, :], mask=mask, other=0.0)
    z = tl.load(z_ptr + e64[:, None] * C + c_offs[None, :], mask=mask, other=0.0)
    sig = tl.sigmoid(z)
    dsilu = sig * (1.0 + z * (1.0 - sig))
    gz = gout * dsilu
    tl.store(gr0_ptr + e64[:, None] * C + c_offs[None, :], gz, mask=mask)
    tl.atomic_add(grd_ptr + dst[:, None] * C + c_offs[None, :], gz, mask=mask)
    tl.atomic_add(grs_ptr + src[:, None] * C + c_offs[None, :], gz, mask=mask)
