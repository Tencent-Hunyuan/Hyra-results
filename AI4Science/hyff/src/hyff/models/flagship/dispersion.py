"""Minimum-image switched BJ pair energy with position, cell and coefficient derivatives."""
import torch
import triton
import triton.language as tl
from triton.language.extra.cuda import libdevice


@triton.jit
def _periodic_disp_kernel(
    FRAC, CELL, B6, PHI, GX, GY, GZ, VIRIAL, N, CELL_GRAD: tl.constexpr,
    R0_POW6: tl.constexpr, RCUT: tl.constexpr, SW_WIDTH: tl.constexpr,
    BI: tl.constexpr, BJ: tl.constexpr,
):
    pid = tl.program_id(0)
    i = pid * BI + tl.arange(0, BI)
    mi = i < N
    fxi = tl.load(FRAC + 3 * i, mask=mi, other=0.0)
    fyi = tl.load(FRAC + 3 * i + 1, mask=mi, other=0.0)
    fzi = tl.load(FRAC + 3 * i + 2, mask=mi, other=0.0)

    c00 = tl.load(CELL + 0)
    c01 = tl.load(CELL + 1)
    c02 = tl.load(CELL + 2)
    c10 = tl.load(CELL + 3)
    c11 = tl.load(CELL + 4)
    c12 = tl.load(CELL + 5)
    c20 = tl.load(CELL + 6)
    c21 = tl.load(CELL + 7)
    c22 = tl.load(CELL + 8)

    rcut2 = RCUT * RCUT
    inv_w = 1.0 / SW_WIDTH
    phi = tl.zeros((BI,), tl.float32)
    gx = tl.zeros((BI,), tl.float32)
    gy = tl.zeros((BI,), tl.float32)
    gz = tl.zeros((BI,), tl.float32)

    if CELL_GRAD:
        bi = tl.load(B6 + i, mask=mi, other=0.)
    for j0 in range(0, N, BJ):
        j = j0 + tl.arange(0, BJ)
        mj = j < N
        fxj = tl.load(FRAC + 3 * j, mask=mj, other=0.0)
        fyj = tl.load(FRAC + 3 * j + 1, mask=mj, other=0.0)
        fzj = tl.load(FRAC + 3 * j + 2, mask=mj, other=0.0)
        bj = tl.load(B6 + j, mask=mj, other=0.0)

        dfx = fxi[:, None] - fxj[None, :]
        dfy = fyi[:, None] - fyj[None, :]
        dfz = fzi[:, None] - fzj[None, :]
        dfx = dfx - libdevice.rint(dfx)
        dfy = dfy - libdevice.rint(dfy)
        dfz = dfz - libdevice.rint(dfz)

        dx = dfx * c00 + dfy * c10 + dfz * c20
        dy = dfx * c01 + dfy * c11 + dfz * c21
        dz = dfx * c02 + dfy * c12 + dfz * c22
        r2 = dx * dx + dy * dy + dz * dz

        active = (i[:, None] != j[None, :]) & mi[:, None] & mj[None, :] & (r2 < rcut2)
        r2_s = tl.where(active, tl.maximum(r2, 1e-8), 1.0)
        r = tl.sqrt(r2_s)
        u = tl.minimum(tl.maximum((RCUT - r) * inv_w, 0.0), 1.0)
        u2 = u * u
        sw = u2 * u * (10.0 - 15.0 * u + 6.0 * u2)
        dsw_dr = -30.0 * u2 * (1.0 - u) * (1.0 - u) * inv_w

        r4 = r2_s * r2_s
        r6 = r4 * r2_s
        inv_denom = 1.0 / (r6 + R0_POW6)
        k_val = inv_denom * sw
        # d/dr [sw / (r^6 + R0^6)] = dsw_dr / denom - 6 r^5 sw / denom^2; divide by r -> 1/r dK/dr
        dk_over_r = (dsw_dr * inv_denom / r) - 6.0 * r4 * sw * inv_denom * inv_denom

        w_bj = tl.where(active, bj[None, :], 0.0)
        phi += tl.sum(w_bj * k_val, axis=1)
        wh = tl.where(r2 > 1e-8, w_bj * dk_over_r, 0.)
        gx += tl.sum(wh * dx, axis=1)
        gy += tl.sum(wh * dy, axis=1)
        gz += tl.sum(wh * dz, axis=1)

        if CELL_GRAD:
            ds = 0.5 * bi[:, None] * wh
            tl.atomic_add(VIRIAL + 0, tl.sum(tl.sum(ds * dfx * dx, 1), 0).to(tl.float64))
            tl.atomic_add(VIRIAL + 1, tl.sum(tl.sum(ds * dfx * dy, 1), 0).to(tl.float64))
            tl.atomic_add(VIRIAL + 2, tl.sum(tl.sum(ds * dfx * dz, 1), 0).to(tl.float64))
            tl.atomic_add(VIRIAL + 3, tl.sum(tl.sum(ds * dfy * dx, 1), 0).to(tl.float64))
            tl.atomic_add(VIRIAL + 4, tl.sum(tl.sum(ds * dfy * dy, 1), 0).to(tl.float64))
            tl.atomic_add(VIRIAL + 5, tl.sum(tl.sum(ds * dfy * dz, 1), 0).to(tl.float64))
            tl.atomic_add(VIRIAL + 6, tl.sum(tl.sum(ds * dfz * dx, 1), 0).to(tl.float64))
            tl.atomic_add(VIRIAL + 7, tl.sum(tl.sum(ds * dfz * dy, 1), 0).to(tl.float64))
            tl.atomic_add(VIRIAL + 8, tl.sum(tl.sum(ds * dfz * dz, 1), 0).to(tl.float64))

    tl.store(PHI + i, phi, mask=mi)
    tl.store(GX + i, gx, mask=mi)
    tl.store(GY + i, gy, mask=mi)
    tl.store(GZ + i, gz, mask=mi)



class PeriodicDispersion(torch.autograd.Function):
    @staticmethod
    def forward(ctx, fractional, cell, b6, s6, r0_pow6, cutoff):
        n = len(b6)
        phi, gx, gy, gz = (torch.empty_like(b6) for _ in range(4))
        virial = torch.zeros(3, 3, device=b6.device, dtype=torch.float64)
        _periodic_disp_kernel[(triton.cdiv(n, 64),)](
            fractional.float().contiguous(), cell.contiguous(), b6.contiguous(), phi, gx, gy, gz,
            virial, n, CELL_GRAD=cell.requires_grad, R0_POW6=r0_pow6, RCUT=cutoff,
            SW_WIDTH=1.5, BI=64, BJ=64, num_warps=4)
        ctx.save_for_backward(cell, b6, s6, phi, gx, gy, gz, virial)
        return -0.5 * s6.double() * (b6.double() * phi.double()).sum()

    @staticmethod
    def backward(ctx, upstream):
        if torch.is_grad_enabled():
            raise RuntimeError("Periodic dispersion supplies first-order inference derivatives only")
        cell, b6, s6, phi, gx, gy, gz, virial = ctx.saved_tensors
        scale = -upstream.double() * s6.double()
        grad_cart = torch.stack((gx, gy, gz), -1).double() * (scale * b6.double())[:, None]
        grad_frac = grad_cart @ cell.T.double()
        return grad_frac, (scale * virial).to(cell), (scale * phi).to(b6), None, None, None
