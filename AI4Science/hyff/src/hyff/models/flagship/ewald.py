"""Single-cell Gaussian reciprocal sum with analytic position and strain gradients."""
import torch
import math
import triton
import triton.language as tl
from hyff.models.periodic_ewald import COULOMB_EV_A, SQRT_2PI
from .kernels import _infer_once_differentiable


@triton.jit
def _ewald_single_fwd_kernel(
    frac_ptr, q_ptr, modes_ptr, re_ptr, im_ptr,
    N, M,
    BLOCK_M: tl.constexpr,
):
    pid = tl.program_id(0)
    m = pid * BLOCK_M + tl.arange(0, BLOCK_M)
    mask = m < M
    m64 = m.to(tl.int64)
    nx = tl.load(modes_ptr + m64 * 3 + 0, mask=mask, other=0.0)
    ny = tl.load(modes_ptr + m64 * 3 + 1, mask=mask, other=0.0)
    nz = tl.load(modes_ptr + m64 * 3 + 2, mask=mask, other=0.0)
    re = tl.zeros((BLOCK_M,), dtype=tl.float32)
    im = tl.zeros((BLOCK_M,), dtype=tl.float32)
    two_pi = 6.283185307179586476925286766559
    for a in range(0, N):
        fx = tl.load(frac_ptr + a * 3 + 0)
        fy = tl.load(frac_ptr + a * 3 + 1)
        fz = tl.load(frac_ptr + a * 3 + 2)
        qa = tl.load(q_ptr + a)
        cyc = fx * nx + fy * ny + fz * nz
        phase = ((cyc - tl.floor(cyc + 0.5)) * two_pi).to(tl.float32)
        re += qa * tl.cos(phase)
        im += qa * tl.sin(phase)
    tl.store(re_ptr + m64, re, mask=mask)
    tl.store(im_ptr + m64, im, mask=mask)


@triton.jit
def _ewald_single_bwd_kernel(
    gR_ptr, gI_ptr, frac_ptr, q_ptr, modes_ptr, dq_ptr, df_ptr,
    N, M,
    BLOCK_M: tl.constexpr,
):
    a = tl.program_id(0).to(tl.int64)
    if a >= N:
        return
    fx = tl.load(frac_ptr + a * 3 + 0)
    fy = tl.load(frac_ptr + a * 3 + 1)
    fz = tl.load(frac_ptr + a * 3 + 2)
    qa = tl.load(q_ptr + a)
    dq = tl.zeros((BLOCK_M,), dtype=tl.float32)
    dfx = tl.zeros((BLOCK_M,), dtype=tl.float32)
    dfy = tl.zeros((BLOCK_M,), dtype=tl.float32)
    dfz = tl.zeros((BLOCK_M,), dtype=tl.float32)
    two_pi = 6.283185307179586476925286766559
    two_pi_f = 6.283185307179586
    offs = tl.arange(0, BLOCK_M)
    for base in range(0, M, BLOCK_M):
        m = base + offs
        mask = m < M
        m64 = m.to(tl.int64)
        nx = tl.load(modes_ptr + m64 * 3 + 0, mask=mask, other=0.0)
        ny = tl.load(modes_ptr + m64 * 3 + 1, mask=mask, other=0.0)
        nz = tl.load(modes_ptr + m64 * 3 + 2, mask=mask, other=0.0)
        gR = tl.load(gR_ptr + m64, mask=mask, other=0.0)
        gI = tl.load(gI_ptr + m64, mask=mask, other=0.0)
        cyc = fx * nx + fy * ny + fz * nz
        phase = ((cyc - tl.floor(cyc + 0.5)) * two_pi).to(tl.float32)
        c = tl.cos(phase)
        s = tl.sin(phase)
        dq += tl.where(mask, gR * c + gI * s, 0.0)
        dth = tl.where(mask, (two_pi_f * qa) * (-gR * s + gI * c), 0.0)
        dfx += dth * nx.to(tl.float32)
        dfy += dth * ny.to(tl.float32)
        dfz += dth * nz.to(tl.float32)
    tl.store(dq_ptr + a, tl.sum(dq, axis=0))
    tl.store(df_ptr + a * 3 + 0, tl.sum(dfx, axis=0).to(tl.float64))
    tl.store(df_ptr + a * 3 + 1, tl.sum(dfy, axis=0).to(tl.float64))
    tl.store(df_ptr + a * 3 + 2, tl.sum(dfz, axis=0).to(tl.float64))


class _EwaldSingleSFInfer(torch.autograd.Function):
    @staticmethod
    def forward(ctx, frac, q, modes_f64):
        frac_c = frac.contiguous()
        q_c = q.contiguous()
        modes_c = modes_f64.contiguous()
        N, M = frac_c.shape[0], modes_c.shape[0]
        re = torch.empty((M,), dtype=torch.float32, device=q_c.device)
        im = torch.empty((M,), dtype=torch.float32, device=q_c.device)
        if M > 0 and N > 0:
            _ewald_single_fwd_kernel[(triton.cdiv(M, 128),)](
                frac_c, q_c, modes_c, re, im, N, M, BLOCK_M=128, num_warps=4,
            )
        elif M > 0:
            re.zero_()
            im.zero_()
        ctx.save_for_backward(frac_c, q_c, modes_c)
        return re, im

    @staticmethod
    @_infer_once_differentiable
    def backward(ctx, gR, gI):
        frac_c, q_c, modes_c = ctx.saved_tensors
        N, M = frac_c.shape[0], modes_c.shape[0]
        dq = torch.empty((N,), dtype=torch.float32, device=q_c.device)
        df = torch.empty((N, 3), dtype=torch.float64, device=q_c.device)
        if N > 0 and M > 0:
            _ewald_single_bwd_kernel[(N,)](
                gR.contiguous(), gI.contiguous(), frac_c, q_c, modes_c, dq, df,
                N, M, BLOCK_M=256, num_warps=4,
            )
        elif N > 0:
            dq.zero_()
            df.zero_()
        return df, dq, None


def fast_ewald_single_infer(pos, cell, q, sigma: float, basis: torch.Tensor, modes_f64: torch.Tensor):
    """Compiled-safe single-graph Gaussian Ewald with exact analytical position & cell/stress grads."""
    reduced = basis.double() @ cell.double()
    inverse = torch.linalg.inv_ex(reduced)[0][0]
    volume = torch.linalg.det(cell.double()).abs()[0]
    frac = pos.double() @ inverse
    frac = frac - frac.detach().floor()
    k = (2.0 * math.pi) * (modes_f64 @ inverse.T)
    k2 = k.square().sum(-1)
    weight = (4.0 * math.pi / volume) * torch.exp(-0.5 * (sigma * sigma) * k2) / k2
    re, im = _EwaldSingleSFInfer.apply(frac, q.float(), modes_f64)
    energy = (
        -q.double().square().sum() / (sigma * SQRT_2PI)
        + (weight * (re.double().square() + im.double().square())).sum()
        + (pos.sum().double() + cell.sum().double()) * 0.0
    )
    return (COULOMB_EV_A * energy).reshape(1)
