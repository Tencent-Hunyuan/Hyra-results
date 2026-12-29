"""Fused Triton edge kernels for HyFF-Next-v2 (gather+rotate, rotate+scatter, rotation-gradient).

All three operators act with the compact kept-row Wigner blocks Dc [E, NNZ] (NNZ = sum_l k_l (2l+1),
rows |m| <= mmax of D^l(R_e), layout per l: row-major [k_l, 2l+1]):

  K1  gather_rotate(Dc, X, idx)      Y[e, i, c]      = sum_j D[e, i, j] X[idx[e], j, c]          [E, n_kept, C]
  K2  rotate_scatter(Dc, Y, idx, N)  O[idx[e], j, c] += sum_i D[e, i, j] Y[e, i, c]             [N, nsh, C]
  K3  rotation_grad(Y, X, idx)       G[e, (i, j)]    = sum_c Y[e, i, c] X[idx[e], j, c]          [E, NNZ]

They are closed under differentiation (K1' = K2 + K3, K2' = K1 + K3, K3' = K1 + K2), so the autograd
Functions below support the double backward needed when forces enter the training loss.
Kernels are generated per (lmax, mmax) as fully unrolled Triton source.  A pure-PyTorch reference of the
same operators is used on CPU and for testing.
"""
from __future__ import annotations

import math
import textwrap
from functools import lru_cache

import torch

from hyff._device import is_nvidia_cuda
from hyff.models import so3


# --------------------------------------------------------------------------------------
# index tables
# --------------------------------------------------------------------------------------

@lru_cache(maxsize=None)
def tables(lmax: int, mmax: int):
    """Per l: kept row indices (kept order), flat SH column indices; compact offsets; dense->compact map."""
    layout = so3.EdgeLayout(lmax, mmax)
    nsh = so3.n_sh(lmax)
    per_l = []
    nnz = 0
    dense_index = []           # flat index into [n_kept, nsh] for each compact entry
    for l in range(lmax + 1):
        rows, _ = layout.rows_per_l[l]
        cols = list(range(l * l, (l + 1) ** 2))
        per_l.append((list(rows), cols, nnz))
        for i in rows:
            for j in cols:
                dense_index.append(i * nsh + j)
        nnz += len(rows) * len(cols)
    return dict(layout=layout, nsh=nsh, n_kept=layout.n_kept, per_l=per_l, nnz=nnz, dense_index=dense_index)


_TABLES = {}    # (lmax, mmax) -> tables(); filled eagerly by prepare() so traced code only does dict lookups
_KERNELS = {}   # (lmax, mmax) -> generated Triton module


def prepare(lmax: int, mmax: int, load_kernels: bool = True):
    """Eagerly build index tables (and load the generated Triton kernels) outside any traced region."""
    key = (lmax, mmax)
    _TABLES[key] = tables(lmax, mmax)
    if load_kernels and key not in _KERNELS:
        _KERNELS[key] = kernels(lmax, mmax)
    return _TABLES[key]


def _tab(lmax, mmax):
    t = _TABLES.get((lmax, mmax))
    return t if t is not None else tables(lmax, mmax)


def _kern(lmax, mmax):
    k = _KERNELS.get((lmax, mmax))
    return k if k is not None else kernels(lmax, mmax)


def compact_index(lmax: int, mmax: int) -> torch.Tensor:
    return torch.tensor(tables(lmax, mmax)['dense_index'], dtype=torch.long)


def compact(dense: torch.Tensor, lmax: int, mmax: int, index: torch.Tensor | None = None) -> torch.Tensor:
    if index is None:
        index = torch.tensor(_tab(lmax, mmax)['dense_index'], device=dense.device)
    return dense.flatten(1).index_select(1, index)


# --------------------------------------------------------------------------------------
# PyTorch reference (CPU / testing)
# --------------------------------------------------------------------------------------

def _blocks(dc, lmax, mmax):
    t = _tab(lmax, mmax)
    out = []
    for rows, cols, off in t['per_l']:
        k, n = len(rows), len(cols)
        out.append((rows, cols, dc[:, off:off + k * n].reshape(-1, k, n)))
    return out


def ref_gather_rotate(dc, x, idx, lmax, mmax):
    t = _tab(lmax, mmax)
    xg = x.index_select(0, idx)
    y = x.new_zeros(idx.shape[0], t['n_kept'], x.shape[2])
    parts = {}
    for rows, cols, d in _blocks(dc, lmax, mmax):
        yl = torch.bmm(d, xg[:, cols[0]:cols[-1] + 1])
        for a, i in enumerate(rows):
            parts[i] = yl[:, a]
    return torch.stack([parts[i] for i in range(t['n_kept'])], 1)


def ref_rotate_scatter(dc, y, idx, n_out, lmax, mmax):
    t = _tab(lmax, mmax)
    msg = []
    for rows, cols, d in _blocks(dc, lmax, mmax):
        msg.append(torch.bmm(d.transpose(1, 2), y[:, rows]))
    msg = torch.cat(msg, 1)
    return y.new_zeros(n_out, t['nsh'], y.shape[2]).index_add_(0, idx, msg)


def ref_rotation_grad(y, x, idx, lmax, mmax):
    xg = x.index_select(0, idx)
    out = []
    t = _tab(lmax, mmax)
    for rows, cols, off in t['per_l']:
        g = torch.einsum('eic,ejc->eij', y[:, rows], xg[:, cols[0]:cols[-1] + 1])
        out.append(g.reshape(g.shape[0], -1))
    return torch.cat(out, 1)


# --------------------------------------------------------------------------------------
# Triton code generation
# --------------------------------------------------------------------------------------

def ref_gather_rotate2(dc, x, idx, x2, idx2, lmax, mmax):
    """Two-source gather + rotate: Y[e] = D[e] (X[idx[e]] + X2[idx2[e]])."""
    return ref_gather_rotate(dc, x, idx, lmax, mmax) + ref_gather_rotate(dc, x2, idx2, lmax, mmax)


def ref_rotation_grad2(y, x, idx, x2, idx2, lmax, mmax):
    """G[e,(i,j)] = sum_c Y[e,i,c] (X[idx[e]] + X2[idx2[e]])[j,c]."""
    return ref_rotation_grad(y, x, idx, lmax, mmax) + ref_rotation_grad(y, x2, idx2, lmax, mmax)


def _gen_source(lmax, mmax):
    t = tables(lmax, mmax)
    nsh, nk, nnz = t['nsh'], t['n_kept'], t['nnz']
    L = []
    # ---- K1: gather + rotate
    L.append('@triton.jit')
    L.append('def k1(D, X, IDX, Y, E, C, BE: tl.constexpr, BC: tl.constexpr):')
    L.append('    e = tl.program_id(0) * BE + tl.arange(0, BE)')
    L.append('    c = tl.program_id(1) * BC + tl.arange(0, BC)')
    L.append('    me = e < E')
    L.append('    m2 = me[:, None] & (c < C)[None, :]')
    L.append('    src = tl.load(IDX + e, mask=me, other=0).to(tl.int64)')
    L.append(f'    xb = X + src[:, None] * ({nsh} * C) + c[None, :]')
    L.append(f'    yb = Y + e.to(tl.int64)[:, None] * ({nk} * C) + c[None, :]')
    L.append(f'    db = D + e.to(tl.int64) * {nnz}')
    for rows, cols, off in t['per_l']:
        for j in cols:
            L.append(f'    x{j} = tl.load(xb + {j} * C, mask=m2, other=0.0)')
        n = len(cols)
        for a, i in enumerate(rows):
            terms = []
            for b, j in enumerate(cols):
                L.append(f'    d_{a}_{b} = tl.load(db + {off + a * n + b}, mask=me, other=0.0)[:, None]')
                terms.append(f'd_{a}_{b} * x{j}')
            L.append(f'    acc = ' + ' + '.join(terms))
            L.append(f'    tl.store(yb + {i} * C, acc, mask=m2)')
    # ---- K2: rotate + scatter (atomic)
    L.append('')
    L.append('@triton.jit')
    L.append('def k2(D, Yin, IDX, OUT, E, C, BE: tl.constexpr, BC: tl.constexpr):')
    L.append('    e = tl.program_id(0) * BE + tl.arange(0, BE)')
    L.append('    c = tl.program_id(1) * BC + tl.arange(0, BC)')
    L.append('    me = e < E')
    L.append('    m2 = me[:, None] & (c < C)[None, :]')
    L.append('    dst = tl.load(IDX + e, mask=me, other=0).to(tl.int64)')
    L.append(f'    ob = OUT + dst[:, None] * ({nsh} * C) + c[None, :]')
    L.append(f'    yb = Yin + e.to(tl.int64)[:, None] * ({nk} * C) + c[None, :]')
    L.append(f'    db = D + e.to(tl.int64) * {nnz}')
    for rows, cols, off in t['per_l']:
        n = len(cols)
        for a, i in enumerate(rows):
            L.append(f'    y{i} = tl.load(yb + {i} * C, mask=m2, other=0.0)')
        for b, j in enumerate(cols):
            terms = []
            for a, i in enumerate(rows):
                L.append(f'    d_{a}_{b} = tl.load(db + {off + a * n + b}, mask=me, other=0.0)[:, None]')
                terms.append(f'd_{a}_{b} * y{i}')
            L.append(f'    acc = ' + ' + '.join(terms))
            L.append(f'    tl.atomic_add(ob + {j} * C, acc, mask=m2, sem="relaxed")')
    # ---- K3: rotation gradient (reduction over channels)
    L.append('')
    L.append('@triton.jit')
    L.append('def k3(Yin, X, IDX, G, E, C, BE: tl.constexpr, BC: tl.constexpr):')
    L.append('    e = tl.program_id(0) * BE + tl.arange(0, BE)')
    L.append('    me = e < E')
    L.append('    src = tl.load(IDX + e, mask=me, other=0).to(tl.int64)')
    L.append(f'    gb = G + e.to(tl.int64) * {nnz}')
    for rows, cols, off in t['per_l']:
        n = len(cols)
        for a in range(len(rows)):
            for b in range(n):
                L.append(f'    g_{off + a * n + b} = tl.zeros((BE,), dtype=tl.float32)')
    L.append('    for c0 in range(0, C, BC):')
    L.append('        c = c0 + tl.arange(0, BC)')
    L.append('        m2 = me[:, None] & (c < C)[None, :]')
    L.append(f'        xb = X + src[:, None] * ({nsh} * C) + c[None, :]')
    L.append(f'        yb = Yin + e.to(tl.int64)[:, None] * ({nk} * C) + c[None, :]')
    for rows, cols, off in t['per_l']:
        n = len(cols)
        for j in cols:
            L.append(f'        x{j} = tl.load(xb + {j} * C, mask=m2, other=0.0)')
        for a, i in enumerate(rows):
            L.append(f'        y{i} = tl.load(yb + {i} * C, mask=m2, other=0.0)')
            for b, j in enumerate(cols):
                L.append(f'        g_{off + a * n + b} += tl.sum(y{i} * x{j}, axis=1)')
    for k in range(nnz):
        L.append(f'    tl.store(gb + {k}, g_{k}, mask=me)')
    # ---- K1b: two-source gather + rotate (Y = D (X[idx] + X2[idx2]))
    L.append('')
    L.append('@triton.jit')
    L.append('def k1b(D, X, IDX, X2, IDX2, Y, E, C, BE: tl.constexpr, BC: tl.constexpr):')
    L.append('    e = tl.program_id(0) * BE + tl.arange(0, BE)')
    L.append('    c = tl.program_id(1) * BC + tl.arange(0, BC)')
    L.append('    me = e < E')
    L.append('    m2 = me[:, None] & (c < C)[None, :]')
    L.append('    src = tl.load(IDX + e, mask=me, other=0).to(tl.int64)')
    L.append('    src2 = tl.load(IDX2 + e, mask=me, other=0).to(tl.int64)')
    L.append(f'    xb = X + src[:, None] * ({nsh} * C) + c[None, :]')
    L.append(f'    xb2 = X2 + src2[:, None] * ({nsh} * C) + c[None, :]')
    L.append(f'    yb = Y + e.to(tl.int64)[:, None] * ({nk} * C) + c[None, :]')
    L.append(f'    db = D + e.to(tl.int64) * {nnz}')
    for rows, cols, off in t['per_l']:
        for j in cols:
            L.append(f'    x{j} = tl.load(xb + {j} * C, mask=m2, other=0.0) + tl.load(xb2 + {j} * C, mask=m2, other=0.0)')
        n = len(cols)
        for a, i in enumerate(rows):
            terms = []
            for b, j in enumerate(cols):
                L.append(f'    d_{a}_{b} = tl.load(db + {off + a * n + b}, mask=me, other=0.0)[:, None]')
                terms.append(f'd_{a}_{b} * x{j}')
            L.append(f'    acc = ' + ' + '.join(terms))
            L.append(f'    tl.store(yb + {i} * C, acc, mask=m2)')
    # ---- K3b: two-source rotation gradient
    L.append('')
    L.append('@triton.jit')
    L.append('def k3b(Yin, X, IDX, X2, IDX2, G, E, C, BE: tl.constexpr, BC: tl.constexpr):')
    L.append('    e = tl.program_id(0) * BE + tl.arange(0, BE)')
    L.append('    me = e < E')
    L.append('    src = tl.load(IDX + e, mask=me, other=0).to(tl.int64)')
    L.append('    src2 = tl.load(IDX2 + e, mask=me, other=0).to(tl.int64)')
    L.append(f'    gb = G + e.to(tl.int64) * {nnz}')
    for rows, cols, off in t['per_l']:
        n = len(cols)
        for a in range(len(rows)):
            for b in range(n):
                L.append(f'    g_{off + a * n + b} = tl.zeros((BE,), dtype=tl.float32)')
    L.append('    for c0 in range(0, C, BC):')
    L.append('        c = c0 + tl.arange(0, BC)')
    L.append('        m2 = me[:, None] & (c < C)[None, :]')
    L.append(f'        xb = X + src[:, None] * ({nsh} * C) + c[None, :]')
    L.append(f'        xb2 = X2 + src2[:, None] * ({nsh} * C) + c[None, :]')
    L.append(f'        yb = Yin + e.to(tl.int64)[:, None] * ({nk} * C) + c[None, :]')
    for rows, cols, off in t['per_l']:
        n = len(cols)
        for j in cols:
            L.append(f'        x{j} = tl.load(xb + {j} * C, mask=m2, other=0.0) + tl.load(xb2 + {j} * C, mask=m2, other=0.0)')
        for a, i in enumerate(rows):
            L.append(f'        y{i} = tl.load(yb + {i} * C, mask=m2, other=0.0)')
            for b, j in enumerate(cols):
                L.append(f'        g_{off + a * n + b} += tl.sum(y{i} * x{j}, axis=1)')
    for k in range(nnz):
        L.append(f'    tl.store(gb + {k}, g_{k}, mask=me)')
    return 'import triton\nimport triton.language as tl\n\n' + '\n'.join(L) + '\n'


@lru_cache(maxsize=None)
def kernels(lmax, mmax):
    import importlib.util
    import os
    import tempfile
    src = _gen_source(lmax, mmax)
    # Triton needs real source files for inspection
    d = os.path.join(tempfile.gettempdir(), 'hyff_next_v2_kernels')
    os.makedirs(d, exist_ok=True)
    path = os.path.join(d, f'edge_l{lmax}_m{mmax}_{abs(hash(src)) % 10**10}.py')
    if not os.path.exists(path):
        with open(path, 'w') as f:
            f.write(src)
    spec = importlib.util.spec_from_file_location(f'hyff_v2_edge_l{lmax}_m{mmax}', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _cfg(c):
    bc = 32 if c <= 32 else 64
    return 32, min(bc, 64)


def tri_gather_rotate(dc, x, idx, lmax, mmax):
    t = _tab(lmax, mmax)
    e, c = idx.shape[0], x.shape[2]
    y = torch.empty(e, t['n_kept'], c, device=x.device, dtype=x.dtype)
    be, bc = _cfg(c)
    grid = (math.ceil(e / be), math.ceil(c / bc))
    _kern(lmax, mmax).k1[grid](dc.contiguous(), x.contiguous(), idx.contiguous(), y, e, c, BE=be, BC=bc, num_warps=4)
    return y


def tri_rotate_scatter(dc, y, idx, n_out, lmax, mmax):
    t = _tab(lmax, mmax)
    e, c = idx.shape[0], y.shape[2]
    out = torch.zeros(n_out, t['nsh'], c, device=y.device, dtype=y.dtype)
    be, bc = _cfg(c)
    grid = (math.ceil(e / be), math.ceil(c / bc))
    _kern(lmax, mmax).k2[grid](dc.contiguous(), y.contiguous(), idx.contiguous(), out, e, c, BE=be, BC=bc, num_warps=4)
    return out


K3_TILE = dict(BE=16, BC=16, num_warps=2)   # tuned on H20 (results/bench_k3.json): ~0.3 ms vs 2.6 ms at BE32/BC64
K12_TILE = dict(BE=32, BC=None, num_warps=4)


def tri_rotation_grad(y, x, idx, lmax, mmax, be=None, bc=None, num_warps=None):
    t = _tab(lmax, mmax)
    e, c = idx.shape[0], x.shape[2]
    g = torch.empty(e, t['nnz'], device=x.device, dtype=x.dtype)
    be = be or K3_TILE['BE']
    bc = bc or K3_TILE['BC']
    grid = (math.ceil(e / be),)
    _kern(lmax, mmax).k3[grid](y.contiguous(), x.contiguous(), idx.contiguous(), g, e, c, BE=be, BC=bc,
                                 num_warps=num_warps or K3_TILE['num_warps'])
    return g


def tri_gather_rotate2(dc, x, idx, x2, idx2, lmax, mmax):
    t = _tab(lmax, mmax)
    e, c = idx.shape[0], x.shape[2]
    y = torch.empty(e, t['n_kept'], c, device=x.device, dtype=x.dtype)
    be, bc = _cfg(c)
    grid = (math.ceil(e / be), math.ceil(c / bc))
    _kern(lmax, mmax).k1b[grid](dc.contiguous(), x.contiguous(), idx.contiguous(), x2.contiguous(), idx2.contiguous(),
                                y, e, c, BE=be, BC=bc, num_warps=4)
    return y


def tri_rotation_grad2(y, x, idx, x2, idx2, lmax, mmax, be=None, bc=None, num_warps=None):
    t = _tab(lmax, mmax)
    e, c = idx.shape[0], x.shape[2]
    g = torch.empty(e, t['nnz'], device=x.device, dtype=x.dtype)
    be = be or K3_TILE['BE']
    bc = bc or K3_TILE['BC']
    grid = (math.ceil(e / be),)
    _kern(lmax, mmax).k3b[grid](y.contiguous(), x.contiguous(), idx.contiguous(), x2.contiguous(), idx2.contiguous(),
                                g, e, c, BE=be, BC=bc, num_warps=num_warps or K3_TILE['num_warps'])
    return g


# --------------------------------------------------------------------------------------
# autograd Functions (closed under differentiation)
# --------------------------------------------------------------------------------------

def _use_triton(t):
    return is_nvidia_cuda(t.device) and t.dtype == torch.float32


def warm(lmax, mmax):
    """Load/compile the generated kernels eagerly (call before torch.compile to avoid tracing file I/O)."""
    return kernels(lmax, mmax)


class GatherRotate(torch.autograd.Function):
    @staticmethod
    def forward(ctx, dc, x, idx, lmax, mmax):
        ctx.save_for_backward(dc, x, idx)
        ctx.lm = (lmax, mmax)
        if _use_triton(x):
            return tri_gather_rotate(dc, x, idx, lmax, mmax)
        return ref_gather_rotate(dc, x, idx, lmax, mmax)

    @staticmethod
    def backward(ctx, gy):
        dc, x, idx = ctx.saved_tensors
        lmax, mmax = ctx.lm
        gdc = gx = None
        if ctx.needs_input_grad[0]:
            gdc = RotationGrad.apply(gy, x, idx, lmax, mmax)
        if ctx.needs_input_grad[1]:
            gx = RotateScatter.apply(dc, gy, idx, x.shape[0], lmax, mmax)
        return gdc, gx, None, None, None


class RotateScatter(torch.autograd.Function):
    @staticmethod
    def forward(ctx, dc, y, idx, n_out, lmax, mmax):
        ctx.save_for_backward(dc, y, idx)
        ctx.lm = (lmax, mmax)
        if _use_triton(y):
            return tri_rotate_scatter(dc, y, idx, n_out, lmax, mmax)
        return ref_rotate_scatter(dc, y, idx, n_out, lmax, mmax)

    @staticmethod
    def backward(ctx, go):
        dc, y, idx = ctx.saved_tensors
        lmax, mmax = ctx.lm
        gdc = gy = None
        if ctx.needs_input_grad[0]:
            gdc = RotationGrad.apply(y, go, idx, lmax, mmax)
        if ctx.needs_input_grad[1]:
            gy = GatherRotate.apply(dc, go, idx, lmax, mmax)
        return gdc, gy, None, None, None, None


class RotationGrad(torch.autograd.Function):
    """G[e,(i,j)] = sum_c Y[e,i,c] X[idx[e],j,c] (bilinear)."""

    @staticmethod
    def forward(ctx, y, x, idx, lmax, mmax):
        ctx.save_for_backward(y, x, idx)
        ctx.lm = (lmax, mmax)
        if _use_triton(x):
            return tri_rotation_grad(y, x, idx, lmax, mmax)
        return ref_rotation_grad(y, x, idx, lmax, mmax)

    @staticmethod
    def backward(ctx, gg):
        y, x, idx = ctx.saved_tensors
        lmax, mmax = ctx.lm
        gy = gx = None
        if ctx.needs_input_grad[0]:
            gy = GatherRotate.apply(gg, x, idx, lmax, mmax)
        if ctx.needs_input_grad[1]:
            gx = RotateScatter.apply(gg, y, idx, x.shape[0], lmax, mmax)
        return gy, gx, None, None, None


def gather_rotate(dc, x, idx, lmax, mmax):
    return GatherRotate.apply(dc, x, idx, lmax, mmax)


def rotate_scatter(dc, y, idx, n_out, lmax, mmax):
    return RotateScatter.apply(dc, y, idx, n_out, lmax, mmax)


class GatherRotate2(torch.autograd.Function):
    """Y[e] = D[e] (X[idx[e]] + X2[idx2[e]]): one pass instead of two GatherRotate + add (and one rotation grad)."""

    @staticmethod
    def forward(ctx, dc, x, idx, x2, idx2, lmax, mmax):
        ctx.save_for_backward(dc, x, idx, x2, idx2)
        ctx.lm = (lmax, mmax)
        if _use_triton(x):
            return tri_gather_rotate2(dc, x, idx, x2, idx2, lmax, mmax)
        return ref_gather_rotate2(dc, x, idx, x2, idx2, lmax, mmax)

    @staticmethod
    def backward(ctx, gy):
        dc, x, idx, x2, idx2 = ctx.saved_tensors
        lmax, mmax = ctx.lm
        gdc = gx = gx2 = None
        if ctx.needs_input_grad[0]:
            gdc = RotationGrad2.apply(gy, x, idx, x2, idx2, lmax, mmax)
        if ctx.needs_input_grad[1]:
            gx = RotateScatter.apply(dc, gy, idx, x.shape[0], lmax, mmax)
        if ctx.needs_input_grad[3]:
            gx2 = RotateScatter.apply(dc, gy, idx2, x2.shape[0], lmax, mmax)
        return gdc, gx, None, gx2, None, None, None


class RotationGrad2(torch.autograd.Function):
    """G[e,(i,j)] = sum_c Y[e,i,c] (X[idx[e]] + X2[idx2[e]])[j,c] (bilinear)."""

    @staticmethod
    def forward(ctx, y, x, idx, x2, idx2, lmax, mmax):
        ctx.save_for_backward(y, x, idx, x2, idx2)
        ctx.lm = (lmax, mmax)
        if _use_triton(x):
            return tri_rotation_grad2(y, x, idx, x2, idx2, lmax, mmax)
        return ref_rotation_grad2(y, x, idx, x2, idx2, lmax, mmax)

    @staticmethod
    def backward(ctx, gg):
        y, x, idx, x2, idx2 = ctx.saved_tensors
        lmax, mmax = ctx.lm
        gy = gx = gx2 = None
        if ctx.needs_input_grad[0]:
            gy = GatherRotate2.apply(gg, x, idx, x2, idx2, lmax, mmax)
        if ctx.needs_input_grad[1]:
            gx = RotateScatter.apply(gg, y, idx, x.shape[0], lmax, mmax)
        if ctx.needs_input_grad[3]:
            gx2 = RotateScatter.apply(gg, y, idx2, x2.shape[0], lmax, mmax)
        return gy, gx, None, gx2, None, None, None


def gather2_rotate(dc, x, idx, x2, idx2, lmax, mmax):
    return GatherRotate2.apply(dc, x, idx, x2, idx2, lmax, mmax)
