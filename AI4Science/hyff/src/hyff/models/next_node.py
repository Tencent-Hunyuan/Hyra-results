"""Shared atom update for eager and frozen unified Hamiltonians."""
import torch

from .l2_potential import _channel_tensor_square, _channel_tensor_vector, _channel_vector_tensor


def smooth_norm(squared):
    """Cancellation-free asinh(sqrt(1 + |v|²) - 1)."""
    return torch.asinh(squared / (1 + torch.sqrt(1 + squared)))


def legacy_norm(squared):
    return torch.asinh(torch.sqrt(squared + 1e-8))


def next_node(block, scalar, vector, tensor, degree, chem, batch_idx, totals_qm, graph_state, n_graphs, *, smooth, wide, zero_allocation=None):
    if zero_allocation is None:
        scalar, alloc = block.elec_attn(scalar, chem, batch_idx, totals_qm, graph_state, n_graphs)
    else:
        alloc = zero_allocation
    vu, vv = block.vector_uv(vector).chunk(2, -1)
    tu, tv = block.tensor_uv(tensor).chunk(2, -1)
    v, t = (vv.double(), tv.double()) if wide else (vv, tv)
    v_sq, t_sq = v.square().sum(1), t.square().sum(1)
    v_unit = (v * torch.rsqrt(1 + v_sq)[:, None]).to(vv.dtype)
    t_unit = (t * torch.rsqrt(1 + t_sq)[:, None]).to(tv.dtype)
    vt, tt = _channel_tensor_vector(t_unit, v_unit), _channel_tensor_square(t_unit)
    norm = smooth_norm if smooth else legacy_norm
    invariants = (norm(v_sq).to(scalar.dtype), norm(t_sq).to(scalar.dtype),
                  (tt * t_unit).sum(1), (v_unit * vt).sum(1), vt.square().sum(1))
    coord = torch.stack((torch.log1p(degree / block.typical_degree),
                         degree / (degree + block.typical_degree)), -1)
    update = block.update_mlp(torch.cat((block.update_norm(scalar), *invariants, coord), -1),
                              torch.cat((chem, alloc), -1))
    us, uvd, uv, utd, ut = update.split((block.hidden,) + (block.tensor_hidden,) * 4, -1)
    vd = torch.asinh((vu * v).sum(1)).to(scalar.dtype)
    td = torch.asinh((tu * t).sum(1)).to(scalar.dtype)
    scalar = scalar + us + block.invariant_out(torch.cat((uvd * vd, utd * td), -1))
    vc, tc = _channel_tensor_vector(tu, v_unit), _channel_vector_tensor(vu, v_unit)
    vector = vector + torch.tanh(uv)[:, None] * (vu + torch.tanh(block.vector_tensor_gain)[None, None] * vc)
    tensor = tensor + torch.tanh(ut)[:, None] * (tu + torch.tanh(block.vector_vector_gain)[None, None] * tc)
    return scalar, vector, tensor, alloc


def next_refinement(refinement, scalar, vector, tensor, *, smooth, wide):
    v, t = refinement.vector_mix(vector), refinement.tensor_mix(tensor)
    v_sq = (v.double() if wide else v).square().sum(1)
    t_sq = (t.double() if wide else t).square().sum(1)
    vn, tn = torch.sqrt(1 + v_sq).to(v.dtype), torch.sqrt(1 + t_sq).to(t.dtype)
    vu, tu = v / vn[:, None], t / tn[:, None]
    tv, tt = _channel_tensor_vector(tu, vu), _channel_tensor_square(tu)
    magnitude = ((smooth_norm(v_sq).to(v.dtype), smooth_norm(t_sq).to(t.dtype)) if smooth
                 else (torch.asinh(vn - 1), torch.asinh(tn - 1)))
    invariants = (*magnitude,
                  (tt * tu).sum(1), (vu * tv).sum(1), tv.square().sum(1))
    delta = refinement.update(torch.cat((refinement.scalar_norm(scalar), *invariants), -1))
    ds, gv, gt = delta.split((refinement.scalar_hidden, refinement.tensor_hidden, refinement.tensor_hidden), -1)
    gains = torch.tanh(refinement.coupling)
    dv = v + gains[0][None, None] * vn[:, None] * tv
    dt = t + tn[:, None] * (gains[1][None, None] * tt
                            + gains[2][None, None] * _channel_vector_tensor(vu, vu))
    return scalar + ds, vector + gv[:, None] * dv, tensor + gt[:, None] * dt
