"""Real spherical harmonics and their Cartesian adjoint for compact Wigner matrices."""
import math

import numpy as np
from numpy.polynomial import Legendre, Polynomial
import torch
import triton
import triton.language as tl


@triton.jit
def _kept_sh_m2_fwd_kernel(
    rp_ptr, norms_ptr, y_ptr,
    E,
    K: tl.constexpr,
    LMAX: tl.constexpr,
    N_ROWS: tl.constexpr,
    BLOCK_E: tl.constexpr,
    BLOCK_K: tl.constexpr,
):
    pid = tl.program_id(0)
    e_offs = pid * BLOCK_E + tl.arange(0, BLOCK_E)
    e_mask = e_offs < E
    e64 = e_offs.to(tl.int64)
    k_offs = tl.arange(0, BLOCK_K)
    k_mask = k_offs < K
    mask = e_mask[:, None] & k_mask[None, :]

    rp_base = e64[:, None] * (3 * K) + k_offs[None, :]
    x = tl.load(rp_ptr + rp_base + 0 * K, mask=mask, other=0.0)
    y = tl.load(rp_ptr + rp_base + 1 * K, mask=mask, other=0.0)
    z = tl.load(rp_ptr + rp_base + 2 * K, mask=mask, other=0.0)

    c2 = x * x - y * y
    s2 = 2.0 * x * y

    y_base = e64[:, None] * (N_ROWS * K) + k_offs[None, :]

    # m = 0 recurrence: P00 = 1, P10 = z, Pl0 = ((2l-1)*z*P_{l-1} - (l-1)*P_{l-2}) / l
    p0_prev2 = tl.full((BLOCK_E, BLOCK_K), 1.0, dtype=tl.float32)
    p0_prev1 = z
    n10 = tl.load(norms_ptr + 1 * 3 + 0)
    tl.store(y_ptr + y_base + 0 * K, n10 * p0_prev1, mask=mask)
    for l in tl.static_range(2, LMAX + 1):
        a = (2.0 * l - 1.0) / l
        b = (l - 1.0) / l
        p_cur = a * z * p0_prev1 - b * p0_prev2
        nl0 = tl.load(norms_ptr + l * 3 + 0)
        row = 3 + 5 * (l - 2)
        tl.store(y_ptr + y_base + row * K, nl0 * p_cur, mask=mask)
        p0_prev2 = p0_prev1
        p0_prev1 = p_cur

    # m = 1 recurrence: P11 = 1, P21 = 3*z, Pl1 = ((2l-1)*z*P_{l-1} - l*P_{l-2}) / (l-1)
    p1_prev2 = tl.full((BLOCK_E, BLOCK_K), 1.0, dtype=tl.float32)
    n11 = tl.load(norms_ptr + 1 * 3 + 1)
    tl.store(y_ptr + y_base + 1 * K, n11 * x, mask=mask)
    tl.store(y_ptr + y_base + 2 * K, n11 * y, mask=mask)
    if LMAX >= 2:
        p1_prev1 = 3.0 * z
        n21 = tl.load(norms_ptr + 2 * 3 + 1)
        tl.store(y_ptr + y_base + (3 + 1) * K, n21 * p1_prev1 * x, mask=mask)
        tl.store(y_ptr + y_base + (3 + 2) * K, n21 * p1_prev1 * y, mask=mask)
        for l in tl.static_range(3, LMAX + 1):
            a = (2.0 * l - 1.0) / (l - 1.0)
            b = (1.0 * l) / (l - 1.0)
            p_cur = a * z * p1_prev1 - b * p1_prev2
            nl1 = tl.load(norms_ptr + l * 3 + 1)
            row = 3 + 5 * (l - 2)
            tl.store(y_ptr + y_base + (row + 1) * K, nl1 * p_cur * x, mask=mask)
            tl.store(y_ptr + y_base + (row + 2) * K, nl1 * p_cur * y, mask=mask)
            p1_prev2 = p1_prev1
            p1_prev1 = p_cur

    # m = 2 recurrence: P22 = 3, P32 = 15*z, Pl2 = ((2l-1)*z*P_{l-1} - (l+1)*P_{l-2}) / (l-2)
    if LMAX >= 2:
        p2_prev2 = tl.full((BLOCK_E, BLOCK_K), 3.0, dtype=tl.float32)
        n22 = tl.load(norms_ptr + 2 * 3 + 2)
        tl.store(y_ptr + y_base + (3 + 3) * K, (n22 * 3.0) * c2, mask=mask)
        tl.store(y_ptr + y_base + (3 + 4) * K, (n22 * 3.0) * s2, mask=mask)
        if LMAX >= 3:
            p2_prev1 = 15.0 * z
            n32 = tl.load(norms_ptr + 3 * 3 + 2)
            tl.store(y_ptr + y_base + (3 + 5 + 3) * K, n32 * p2_prev1 * c2, mask=mask)
            tl.store(y_ptr + y_base + (3 + 5 + 4) * K, n32 * p2_prev1 * s2, mask=mask)
            for l in tl.static_range(4, LMAX + 1):
                a = (2.0 * l - 1.0) / (l - 2.0)
                b = (l + 1.0) / (l - 2.0)
                p_cur = a * z * p2_prev1 - b * p2_prev2
                nl2 = tl.load(norms_ptr + l * 3 + 2)
                row = 3 + 5 * (l - 2)
                tl.store(y_ptr + y_base + (row + 3) * K, nl2 * p_cur * c2, mask=mask)
                tl.store(y_ptr + y_base + (row + 4) * K, nl2 * p_cur * s2, mask=mask)
                p2_prev2 = p2_prev1
                p2_prev1 = p_cur


@triton.jit
def _kept_sh_m2_bwd1_kernel(
    gy_ptr, rp_ptr, norms_ptr, grp_ptr,
    E,
    K: tl.constexpr,
    LMAX: tl.constexpr,
    N_ROWS: tl.constexpr,
    BLOCK_E: tl.constexpr,
    BLOCK_K: tl.constexpr,
):
    pid = tl.program_id(0)
    e_offs = pid * BLOCK_E + tl.arange(0, BLOCK_E)
    e_mask = e_offs < E
    e64 = e_offs.to(tl.int64)
    k_offs = tl.arange(0, BLOCK_K)
    k_mask = k_offs < K
    mask = e_mask[:, None] & k_mask[None, :]

    rp_base = e64[:, None] * (3 * K) + k_offs[None, :]
    x = tl.load(rp_ptr + rp_base + 0 * K, mask=mask, other=0.0)
    y = tl.load(rp_ptr + rp_base + 1 * K, mask=mask, other=0.0)
    z = tl.load(rp_ptr + rp_base + 2 * K, mask=mask, other=0.0)

    c2 = x * x - y * y
    s2 = 2.0 * x * y

    gy_base = e64[:, None] * (N_ROWS * K) + k_offs[None, :]

    gx = tl.zeros((BLOCK_E, BLOCK_K), dtype=tl.float32)
    gy_c = tl.zeros((BLOCK_E, BLOCK_K), dtype=tl.float32)
    gz = tl.zeros((BLOCK_E, BLOCK_K), dtype=tl.float32)

    # m = 0: dY/dz = n * P'
    p0_2 = tl.full((BLOCK_E, BLOCK_K), 1.0, dtype=tl.float32)
    p0_1 = z
    d0_2 = tl.zeros((BLOCK_E, BLOCK_K), dtype=tl.float32)
    d0_1 = tl.full((BLOCK_E, BLOCK_K), 1.0, dtype=tl.float32)
    n10 = tl.load(norms_ptr + 1 * 3 + 0)
    g10 = tl.load(gy_ptr + gy_base + 0 * K, mask=mask, other=0.0)
    gz += g10 * n10
    for l in tl.static_range(2, LMAX + 1):
        a = (2.0 * l - 1.0) / l
        b = (l - 1.0) / l
        p_cur = a * z * p0_1 - b * p0_2
        d_cur = a * (p0_1 + z * d0_1) - b * d0_2
        nl0 = tl.load(norms_ptr + l * 3 + 0)
        row = 3 + 5 * (l - 2)
        g = tl.load(gy_ptr + gy_base + row * K, mask=mask, other=0.0)
        gz += g * (nl0 * d_cur)
        p0_2, p0_1 = p0_1, p_cur
        d0_2, d0_1 = d0_1, d_cur

    # m = 1: Y+1 = n*P*x, Y-1 = n*P*y
    p1_2 = tl.full((BLOCK_E, BLOCK_K), 1.0, dtype=tl.float32)
    d1_2 = tl.zeros((BLOCK_E, BLOCK_K), dtype=tl.float32)
    n11 = tl.load(norms_ptr + 1 * 3 + 1)
    gp = tl.load(gy_ptr + gy_base + 1 * K, mask=mask, other=0.0)
    gm = tl.load(gy_ptr + gy_base + 2 * K, mask=mask, other=0.0)
    gx += gp * n11
    gy_c += gm * n11
    if LMAX >= 2:
        p1_1 = 3.0 * z
        d1_1 = tl.full((BLOCK_E, BLOCK_K), 3.0, dtype=tl.float32)
        n21 = tl.load(norms_ptr + 2 * 3 + 1)
        gp = tl.load(gy_ptr + gy_base + (3 + 1) * K, mask=mask, other=0.0)
        gm = tl.load(gy_ptr + gy_base + (3 + 2) * K, mask=mask, other=0.0)
        gx += gp * (n21 * p1_1)
        gy_c += gm * (n21 * p1_1)
        gz += (gp * x + gm * y) * (n21 * d1_1)
        for l in tl.static_range(3, LMAX + 1):
            a = (2.0 * l - 1.0) / (l - 1.0)
            b = (1.0 * l) / (l - 1.0)
            p_cur = a * z * p1_1 - b * p1_2
            d_cur = a * (p1_1 + z * d1_1) - b * d1_2
            nl1 = tl.load(norms_ptr + l * 3 + 1)
            row = 3 + 5 * (l - 2)
            gp = tl.load(gy_ptr + gy_base + (row + 1) * K, mask=mask, other=0.0)
            gm = tl.load(gy_ptr + gy_base + (row + 2) * K, mask=mask, other=0.0)
            gx += gp * (nl1 * p_cur)
            gy_c += gm * (nl1 * p_cur)
            gz += (gp * x + gm * y) * (nl1 * d_cur)
            p1_2, p1_1 = p1_1, p_cur
            d1_2, d1_1 = d1_1, d_cur

    # m = 2: Y+2 = n*P*(x^2 - y^2), Y-2 = n*P*(2*x*y)
    if LMAX >= 2:
        p2_2 = tl.full((BLOCK_E, BLOCK_K), 3.0, dtype=tl.float32)
        d2_2 = tl.zeros((BLOCK_E, BLOCK_K), dtype=tl.float32)
        n22 = tl.load(norms_ptr + 2 * 3 + 2)
        gp = tl.load(gy_ptr + gy_base + (3 + 3) * K, mask=mask, other=0.0)
        gm = tl.load(gy_ptr + gy_base + (3 + 4) * K, mask=mask, other=0.0)
        w = n22 * 3.0
        gx += w * (gp * (2.0 * x) + gm * (2.0 * y))
        gy_c += w * (gp * (-2.0 * y) + gm * (2.0 * x))
        if LMAX >= 3:
            p2_1 = 15.0 * z
            d2_1 = tl.full((BLOCK_E, BLOCK_K), 15.0, dtype=tl.float32)
            n32 = tl.load(norms_ptr + 3 * 3 + 2)
            gp = tl.load(gy_ptr + gy_base + (3 + 5 + 3) * K, mask=mask, other=0.0)
            gm = tl.load(gy_ptr + gy_base + (3 + 5 + 4) * K, mask=mask, other=0.0)
            w = n32 * p2_1
            gx += w * (gp * (2.0 * x) + gm * (2.0 * y))
            gy_c += w * (gp * (-2.0 * y) + gm * (2.0 * x))
            gz += (gp * c2 + gm * s2) * (n32 * d2_1)
            for l in tl.static_range(4, LMAX + 1):
                a = (2.0 * l - 1.0) / (l - 2.0)
                b = (l + 1.0) / (l - 2.0)
                p_cur = a * z * p2_1 - b * p2_2
                d_cur = a * (p2_1 + z * d2_1) - b * d2_2
                nl2 = tl.load(norms_ptr + l * 3 + 2)
                row = 3 + 5 * (l - 2)
                gp = tl.load(gy_ptr + gy_base + (row + 3) * K, mask=mask, other=0.0)
                gm = tl.load(gy_ptr + gy_base + (row + 4) * K, mask=mask, other=0.0)
                w = nl2 * p_cur
                gx += w * (gp * (2.0 * x) + gm * (2.0 * y))
                gy_c += w * (gp * (-2.0 * y) + gm * (2.0 * x))
                gz += (gp * c2 + gm * s2) * (nl2 * d_cur)
                p2_2, p2_1 = p2_1, p_cur
                d2_2, d2_1 = d2_1, d_cur

    tl.store(grp_ptr + rp_base + 0 * K, gx, mask=mask)
    tl.store(grp_ptr + rp_base + 1 * K, gy_c, mask=mask)
    tl.store(grp_ptr + rp_base + 2 * K, gz, mask=mask)


def _harmonic_coefficients(lmax,device,dtype):
    # N_lm d^m P_l(z)/dz^m multiplies Re/Im (x+iy)^m.
    coeffs=np.zeros(((lmax+1)**2,lmax+1))
    divisors=np.ones((lmax+1,3))
    for l in range(lmax+1):
        leg=Legendre.basis(l).convert(kind=Polynomial)
        for n in range(-l,l+1):
            m=abs(n)
            norm=math.sqrt((2*l+1)*math.factorial(l-m)/math.factorial(l+m))*(math.sqrt(2.) if m else 1.)
            poly=norm*leg.deriv(m)
            coeffs[l*l+l+n,:len(poly.coef)]=poly.coef
            if 0<=n<=2:
                divisors[l,n]=(4 if n==2 else 1)*poly(1.)
    return torch.as_tensor(coeffs,device=device,dtype=dtype),torch.as_tensor(1/divisors,device=device,dtype=dtype)


def tangent_tables(lmax, device):
    pc, scales = _harmonic_coefficients(lmax, device, torch.float64)
    degrees, orders, offsets = [], [], []
    start = 0
    for l in range(lmax + 1):
        for m in range(-l, l + 1):
            degrees.append(l)
            orders.append(m)
            offsets.append(start + m + l)
        start += (2*l+1) * min(5,2*l+1)
    metadata = torch.tensor([degrees, orders, offsets], device=device, dtype=torch.int32)
    inv = scales[metadata[0].long()].T.contiguous()
    return metadata, pc.T.contiguous(), inv


@triton.jit
def _hessian_times(xx,xy,xz,yz,zz, x,y,z):
    return xx*x+xy*y+xz*z, xy*x-xx*y+yz*z, xz*x+yz*y+zz*z


@triton.jit
def _tangent(Rot, Meta, Poly, Inv, Out, G, GR, E:tl.constexpr, LMAX:tl.constexpr, H:tl.constexpr,
             D:tl.constexpr, B:tl.constexpr, C:tl.constexpr, VJP:tl.constexpr, WIDE:tl.constexpr):
    i = tl.program_id(0)*B + tl.arange(0,B)
    n = tl.arange(0,C)
    active = (i[:,None]<E) & (n[None,:]<H)
    d = tl.load(Meta+n,n<H,0)
    m = tl.load(Meta+H+n,n<H,0)
    column = tl.load(Meta+2*H+n,n<H,0)
    stride = 2*d+1
    typ:tl.constexpr = tl.float64 if WIDE else tl.float32
    ax = tl.load(Rot+9*i,i<E,0.).to(typ)[:,None]
    ay = tl.load(Rot+9*i+1,i<E,0.).to(typ)[:,None]
    az = tl.load(Rot+9*i+2,i<E,0.).to(typ)[:,None]
    bx = tl.load(Rot+9*i+3,i<E,0.).to(typ)[:,None]
    by = tl.load(Rot+9*i+4,i<E,0.).to(typ)[:,None]
    bz = tl.load(Rot+9*i+5,i<E,0.).to(typ)[:,None]
    x = tl.load(Rot+9*i+6,i<E,0.).to(typ)[:,None]
    y = tl.load(Rot+9*i+7,i<E,0.).to(typ)[:,None]
    z = tl.load(Rot+9*i+8,i<E,0.).to(typ)[:,None]
    zero = tl.full((B,C),0.,typ)
    p,p1,p2,p3 = zero,zero,zero,zero
    for j in tl.static_range(LMAX+1):
        c = tl.load(Poly+(LMAX-j)*H+n,n<H,0.).to(typ)
        if VJP:
            p3 = p3*z+3.*p2
        p2,p1,p = p2*z+2.*p1,p1*z+p,p*z+c[None,:]
    unsigned = tl.abs(m)[None,:]
    order = unsigned.to(typ)
    neg = m[None,:]<0
    re = tl.full((B,1),1.,typ)
    im = tl.full((B,1),0.,typ)
    t,fx,fy,fxx,fxy,fxxx,fxxy = zero,zero,zero,zero,zero,zero,zero
    # Derivatives along x and y are the real or imaginary parts of lower powers.
    for k in tl.static_range(LMAX+1):
        a, b = tl.where(neg,im,re), tl.where(neg,re,-im)
        t = tl.where(unsigned==k,a,t)
        fx = tl.where(unsigned==k+1,a,fx)
        fy = tl.where(unsigned==k+1,b,fy)
        fxx = tl.where(unsigned==k+2,a,fxx)
        fxy = tl.where(unsigned==k+2,b,fxy)
        if VJP:
            fxxx = tl.where(unsigned==k+3,a,fxxx)
            fxxy = tl.where(unsigned==k+3,b,fxxy)
        re,im = x*re-y*im, x*im+y*re
    fx,fy = order*fx,order*fy
    order2 = order*(order-1.)
    fxx,fxy = order2*fxx,order2*fxy
    hx,hy,hz = p*fx,p*fy,p1*t
    xx,xy,xz,yz,zz = p*fxx,p*fxy,p1*fx,p1*fy,p2*t
    hax,hay,haz = _hessian_times(xx,xy,xz,yz,zz,ax,ay,az)
    hbx,hby,hbz = _hessian_times(xx,xy,xz,yz,zz,bx,by,bz)
    inv0 = tl.load(Inv+n,n<H,0.).to(typ)[None,:]
    inv1 = tl.load(Inv+H+n,n<H,0.).to(typ)[None,:]
    inv2 = tl.load(Inv+2*H+n,n<H,0.).to(typ)[None,:]
    index = i[:,None]*D + column[None,:]
    width = stride[None,:]
    first, second = active & (d[None,:]>0), active & (d[None,:]>1)
    if not VJP:
        tl.store(Out+index,p*t*inv0,active)
        tl.store(Out+index+width,(ax*hx+ay*hy+az*hz)*inv1,first)
        tl.store(Out+index+2*width,(bx*hx+by*hy+bz*hz)*inv1,first)
        tl.store(Out+index+3*width,((ax*hax-bx*hbx)+(ay*hay-by*hby)+(az*haz-bz*hbz))*inv2,second)
        tl.store(Out+index+4*width,2.*(ax*hbx+ay*hby+az*hbz)*inv2,second)
    else:
        g = tl.load(G+index,active,0.).to(typ)*inv0
        ga = tl.load(G+index+width,first,0.).to(typ)*inv1
        gb = tl.load(G+index+2*width,first,0.).to(typ)*inv1
        gc = tl.load(G+index+3*width,second,0.).to(typ)*inv2
        gs = tl.load(G+index+4*width,second,0.).to(typ)*inv2
        tl.store(GR+9*i,tl.sum(ga*hx+2.*(gc*hax+gs*hbx),1),i<E)
        tl.store(GR+9*i+1,tl.sum(ga*hy+2.*(gc*hay+gs*hby),1),i<E)
        tl.store(GR+9*i+2,tl.sum(ga*hz+2.*(gc*haz+gs*hbz),1),i<E)
        tl.store(GR+9*i+3,tl.sum(gb*hx+2.*(gs*hax-gc*hbx),1),i<E)
        tl.store(GR+9*i+4,tl.sum(gb*hy+2.*(gs*hay-gc*hby),1),i<E)
        tl.store(GR+9*i+5,tl.sum(gb*hz+2.*(gs*haz-gc*hbz),1),i<E)
        # Contract the harmonic's third derivative with the two spin-2 tangents.
        md = gc*((ax*ax-bx*bx)-(ay*ay-by*by))+2.*gs*(ax*bx-ay*by)
        mxy = gc*(ax*ay-bx*by)+gs*(ax*by+ay*bx)
        mxz = gc*(ax*az-bx*bz)+gs*(ax*bz+az*bx)
        myz = gc*(ay*az-by*bz)+gs*(ay*bz+az*by)
        mzz = gc*(az*az-bz*bz)+2.*gs*az*bz
        order3 = order2*(order-2.)
        fxxx,fxxy = order3*fxxx,order3*fxxy
        dx = p*(fxxx*md+2.*fxxy*mxy)+2.*p1*(fxx*mxz+fxy*myz)+p2*fx*mzz
        dy = p*(fxxy*md-2.*fxxx*mxy)+2.*p1*(fxy*mxz-fxx*myz)+p2*fy*mzz
        dz = p1*(fxx*md+2.*fxy*mxy)+2.*p2*(fx*mxz+fy*myz)+p3*t*mzz
        tl.store(GR+9*i+6,tl.sum(g*hx+ga*hax+gb*hbx+dx,1),i<E)
        tl.store(GR+9*i+7,tl.sum(g*hy+ga*hay+gb*hby+dy,1),i<E)
        tl.store(GR+9*i+8,tl.sum(g*hz+ga*haz+gb*hbz+dz,1),i<E)


class TangentWigner(torch.autograd.Function):
    @staticmethod
    def forward(ctx, rot, meta, poly, inv, lmax, wide):
        e, h = len(rot), (lmax+1)**2
        d = sum((2*l+1)*min(5,2*l+1) for l in range(lmax+1))
        rot = rot.contiguous()
        out = rot.new_empty(e,d)
        ctx.options = e,lmax,h,d,8,triton.next_power_of_2(h)
        _tangent[(triton.cdiv(e,8),)](rot,meta,poly,inv,out,rot,rot,*ctx.options,False,wide)
        ctx.save_for_backward(rot,meta,poly,inv)
        ctx.wide = wide
        return out

    @staticmethod
    def backward(ctx, grad):
        if torch.is_grad_enabled():
            raise RuntimeError("Tangent Wigner rotation supports first-order force evaluation")
        rot,meta,poly,inv = ctx.saved_tensors
        gr = torch.empty_like(rot)
        _tangent[(triton.cdiv(len(rot),8),)](rot,meta,poly,inv,rot,grad.contiguous(),gr,*ctx.options,True,ctx.wide)
        return gr,None,None,None,None,None
