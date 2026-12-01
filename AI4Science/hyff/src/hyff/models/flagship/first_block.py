"""Scalar-source first SO(2) interaction for a fixed composition and electronic state."""
import copy
import math

import torch
from torch import nn
import torch.nn.functional as F
import triton
import triton.language as tl

from hyff.kernels.quintic import QuinticTable


@triton.jit
def _frame_sum(Rows, Rotation, Counts, Offsets, Order, Column, Aggregate,
               L: tl.constexpr, SH: tl.constexpr, NNZ: tl.constexpr, C: tl.constexpr,
               BE: tl.constexpr, BC: tl.constexpr):
    atom, harmonic = tl.program_id(0), tl.program_id(1)
    degree = tl.load(Order + harmonic)
    column = tl.load(Column + harmonic)
    count, start = tl.load(Counts + atom), tl.load(Offsets + atom)
    slots, channels = tl.arange(0, BE), tl.arange(0, BC)
    values = tl.full((BE, BC), 0., tl.float32)
    for group in range(tl.cdiv(count, BE)):
        idx = group*BE + slots
        edge = (start+idx).to(tl.int64)
        weight = tl.load(Rotation + edge*NNZ + column, idx<count, 0.)
        message = tl.load(Rows + ((edge*L+degree)*C)[:,None] + channels[None,:],
                          (idx[:,None]<count) & (channels[None,:]<C), 0.)
        values += weight[:,None]*message
    tl.store(Aggregate + (atom*SH+harmonic)*C + channels, tl.sum(values,0), channels<C)


@triton.jit
def _frame_sum_vjp(Rows, Rotation, Dst, Counts, Offsets, DegreeStart, Grad, GRows, GRotation,
                   N: tl.constexpr, E: tl.constexpr, L: tl.constexpr, SH: tl.constexpr,
                   NNZ: tl.constexpr, C: tl.constexpr, BE: tl.constexpr, BC: tl.constexpr):
    edge = (tl.program_id(0)*BE + tl.arange(0,BE)).to(tl.int64)
    degree = tl.program_id(1)
    channels = tl.arange(0,BC)
    active = edge < (tl.load(Offsets + N-1)+tl.load(Counts + N-1))
    atom = tl.load(Dst+edge,active,0)
    column = tl.load(DegreeStart+degree)
    row_index = ((edge*L+degree)*C)[:,None]+channels[None,:]
    message = tl.load(Rows+row_index, active[:,None] & (channels[None,:]<C), 0.)
    grad_row = tl.full((BE,BC),0.,tl.float32)
    for m in range(2*degree+1):
        g = tl.load(Grad+((atom*SH+degree*degree+m)*C)[:,None]+channels[None,:],
                    active[:,None] & (channels[None,:]<C), 0.)
        w = tl.load(Rotation+edge*NNZ + column+m,active,0.)
        grad_row += g*w[:,None]
        tl.store(GRotation+edge*NNZ+column+m,tl.sum(g*message,1),edge<E)
    tl.store(GRows+row_index,grad_row,(edge[:,None]<E) & (channels[None,:]<C))


class _FrameSum(torch.autograd.Function):
    """Reduce compact m=0 rotations over sorted destination segments and differentiate both operands."""
    @staticmethod
    def forward(ctx, rows, rotation, dst, counts, offsets, order, columns, starts):
        edges, degrees, channels = rows.shape
        n, sh, nnz = len(counts), len(order), rotation.shape[1]
        result = rows.new_empty(n, sh, channels)
        _frame_sum[(n,sh)](rows,rotation,counts,offsets,order,columns,result,
                           degrees,sh,nnz,channels,32,triton.next_power_of_2(channels),num_warps=4)
        ctx.save_for_backward(rows,rotation,dst,counts,offsets,starts)
        return result

    @staticmethod
    def backward(ctx, grad):
        if torch.is_grad_enabled():
            raise RuntimeError("The first interaction supplies first-order inference derivatives only")
        rows,rotation,dst,counts,offsets,starts = ctx.saved_tensors
        e,l,c = rows.shape
        gr = torch.empty_like(rows)
        gw = torch.zeros_like(rotation)
        if e:
            _frame_sum_vjp[(triton.cdiv(e,8),l)](rows,rotation,dst,counts,offsets,starts,grad.contiguous(),gr,gw,
                  len(counts),e,l,grad.shape[1],rotation.shape[1],c,8,triton.next_power_of_2(c),num_warps=4)
        return gr,gw,None,None,None,None,None,None


@triton.jit
def _first_table(Distance, Valid, Src, Dst, Species, Coeff, Output, Derivative,
                 E: tl.constexpr, WIDTH: tl.constexpr, PAIRS: tl.constexpr, I: tl.constexpr,
                 LOWER: tl.constexpr, UPPER: tl.constexpr, BE: tl.constexpr, BC: tl.constexpr):
    edge = tl.program_id(0)*BE + tl.arange(0,BE)
    channel = tl.program_id(1)*BC + tl.arange(0,BC)
    mask = edge < E
    valid = tl.load(Valid + edge,mask,0).to(tl.int1)
    r = tl.load(Distance + edge,mask,LOWER)
    dst = tl.load(Dst + edge,valid,0)
    src = tl.load(Src + edge,valid,0)
    pair = tl.load(Species + dst)*PAIRS + tl.load(Species + src)
    inv: tl.constexpr = I / (UPPER-LOWER)
    coordinate = tl.minimum(tl.maximum((r-LOWER)*inv,0.),I)
    index = tl.minimum(coordinate.to(tl.int32),I-1)
    x = (coordinate-index)[:,None]
    base = ((pair*I+index).to(tl.int64)*6*WIDTH)[:,None]+channel[None,:]
    live = valid[:,None] & (channel[None,:]<WIDTH)
    value = tl.load(Coeff+base+5*WIDTH,live,0.)
    slope = tl.full((BE,BC),0.,tl.float32)
    for power in tl.static_range(4,-1,-1):
        slope = slope*x + value
        value = value*x + tl.load(Coeff+base+power*WIDTH,live,0.)
    address = edge[:,None]*WIDTH+channel[None,:]
    store = mask[:,None] & (channel[None,:]<WIDTH)
    tl.store(Output+address,value,store)
    tl.store(Derivative+address,tl.where((r[:,None]>=LOWER)&(r[:,None]<UPPER),slope*inv,0.),store)


class _FirstTable(torch.autograd.Function):
    @staticmethod
    def forward(ctx, r, valid, src, dst, species, coeff, lower, upper):
        pairs, intervals, _, width = coeff.shape
        rows = r.new_empty(len(r),width)
        slopes = torch.empty_like(rows)
        _first_table[(triton.cdiv(len(r),8),triton.cdiv(width,64))](
            r,valid,src,dst,species,coeff,rows,slopes,len(r),width,math.isqrt(pairs),
            intervals,lower,upper,8,64,num_warps=4)
        ctx.save_for_backward(slopes)
        return rows

    @staticmethod
    def backward(ctx, grad):
        if torch.is_grad_enabled():
            raise RuntimeError("The first interaction supplies first-order inference derivatives only")
        slopes, = ctx.saved_tensors
        return (grad*slopes).sum(-1), None, None, None, None, None, None, None


def _compile_first_rows(first, radial_basis, switch, z):
    # Within a fixed composition and charge, the first-block inputs are constant per
    # element. Its complete m=0 response is a scalar function of distance per directed pair.
    device = z.device
    atomic_numbers = z.detach().cpu()
    species, ids = torch.unique(atomic_numbers, sorted=True, return_inverse=True)
    cutoff = float(first.block.cutoff)
    lower = .55 if cutoff-first.block.switch_width >= .55 else 0.
    intervals = math.ceil((cutoff-lower)*100)
    width = (first.block.lmax+1)*first.block.edge_channels
    # Many-species systems evaluate the identical trained maps directly to bound setup storage.
    if len(species)**2*intervals*6*width*4 > 96*1024**2:
        return None, None, lower
    centers = [int(torch.nonzero(ids==i,as_tuple=True)[0][0]) for i in range(len(species))]
    def constants(x):
        return x.detach().to(device="cpu",dtype=torch.float64)
    rbf = copy.deepcopy(radial_basis).cpu().double()
    b = first.block
    ce = b.edge_channels
    w1,w2,out,angular = (constants(w) for w in
        (b.radial[0].weight,b.radial[2].weight,b.radial_out.weight[:2*ce],b.so2[0].w0[:ce]))
    b1,b2 = constants(b.radial[0].bias),constants(b.radial[2].bias)
    angular_bias = torch.zeros(width,dtype=torch.float64)
    angular_bias[:ce] = constants(b.so2[0].b0)
    dst_rad,src_rad,source,receiver = (constants(w)[centers] for w in
        (first.radial_dst,first.radial_src,first.sender,first.receiver))
    coeff = torch.empty(len(species)**2, intervals, 6, width, dtype=torch.float32, device=device)
    for i in range(len(species)):
        for j in range(len(species)):
            def radial(r):
                h = F.silu(F.linear(rbf(r),w1,b1)+dst_rad[i]+src_rad[j])
                h = F.silu(F.linear(h,w2,b2))
                inject,mul = F.linear(h,out).chunk(2,-1)
                projected = ((source[j]+receiver[i]*inject)*mul)@angular + angular_bias
                return projected*(switch(r,cutoff,b.switch_width)*b.inv_avg)[:,None]
            row = QuinticTable.compile(radial,cutoff,intervals,lower)
            coeff[i*len(species)+j].copy_(row.coefficients)
    return coeff, ids.to(device=device,dtype=torch.int32), lower


class FirstInteraction(nn.Module):
    def __init__(self, block, initial_scalar, compact_offsets, radial_basis, switch, z):
        super().__init__()
        self.block = block
        degrees = [degree for degree in range(len(compact_offsets)) for _ in range(2*degree+1)]
        columns = [offset+m for degree,offset in enumerate(compact_offsets) for m in range(2*degree+1)]
        for name, entries in (("order", degrees), ("columns", columns), ("starts", compact_offsets)):
            self.register_buffer(name,torch.tensor(entries,device=initial_scalar.device,dtype=torch.int32),persistent=False)
        normalized = block.s_norm(initial_scalar)
        for name, projection in (('radial_dst', block.rad_dst), ('radial_src', block.rad_src),
                                 ('sender', block.src_scalar), ('receiver', block.dst_scalar)):
            self.register_buffer(name, projection(normalized).detach(), persistent=False)

        coeff, species, self.lower = _compile_first_rows(self,radial_basis,switch,z)
        self.register_buffer("coefficients",coeff,persistent=False)
        self.register_buffer("species",species,persistent=False)

    def forward(self, basis, compact, src, dst, envelope, counts, offsets, distance, active):
        if self.coefficients is not None:
            rows = _FirstTable.apply(distance,active,src,dst,self.species,self.coefficients,self.lower,self.block.cutoff)
            rows = rows.reshape(-1,self.block.lmax+1,self.block.edge_channels)
        else:
            rows = self.direct_rows(basis,src,dst,envelope)
        return _FrameSum.apply(rows.contiguous(),compact.contiguous(),dst,counts,offsets,
                               self.order,self.columns,self.starts)

    def direct_rows(self, basis, src, dst, envelope):
        b = self.block
        ce = b.edge_channels
        h = b.radial[1](b.radial[0](basis) + self.radial_dst[dst] + self.radial_src[src])
        h = b.radial[3](b.radial[2](h))
        inject, multiplier = F.linear(h, b.radial_out.weight[:2 * ce]).chunk(2, -1)
        scalar = (self.sender[src] + self.receiver[dst] * inject) * multiplier
        so2 = b.so2[0]
        rows = (scalar @ so2.w0[:ce]).reshape(-1, b.lmax + 1, ce)
        rows = torch.cat((rows[:, :1] + so2.b0, rows[:, 1:]), dim=1)
        rows = rows * (envelope * b.inv_avg)[:, None, None]
        return rows
