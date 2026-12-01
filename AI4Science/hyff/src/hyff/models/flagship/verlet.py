"""One persistent GPU cell list and a compact, aligned active edge array."""
import math
from types import SimpleNamespace

import numpy as np
import torch
import triton
import triton.language as tl

from hyff.graph import cell_list_edges, edge_geometry
from hyff.md.device.neighbor_matrix import FixedExclusiveScan, NativeMatrixUpdater


@triton.jit
def _mark(Position, Cell, Neighbors, Images, Selected, Counts,
          K: tl.constexpr, R2: tl.constexpr, B: tl.constexpr):
    i = tl.program_id(0)
    slot = tl.arange(0, B)
    off = i * K + slot
    j = tl.load(Neighbors + off, slot < K, -1)
    valid = (slot < K) & (j >= 0)
    r2 = tl.full((B,), 0., tl.float32)
    for axis in tl.static_range(3):
        d = tl.load(Position + j * 3 + axis, valid, 0.) - tl.load(Position + i * 3 + axis)
        for row in tl.static_range(3):
            d += tl.load(Images + off * 3 + row, valid, 0) * tl.load(Cell + row * 3 + axis)
        r2 += d * d
    keep = valid & (r2 < R2)
    tl.store(Selected + off, keep, slot < K)
    tl.store(Counts + i, tl.sum(keep.to(tl.int32), 0))


@triton.jit
def _pack(Selected, Counts, Offsets, Neighbors, Images, Src, Dst, OutImages, Status,
          K: tl.constexpr, CAP: tl.constexpr, B: tl.constexpr):
    i = tl.program_id(0)
    slot = tl.arange(0, B)
    row = i * K + slot
    keep = tl.load(Selected + row, slot < K, 0).to(tl.int1)
    begin = tl.load(Offsets + i)
    if begin + tl.load(Counts + i) > CAP:
        tl.atomic_or(Status, 32)
    idx = begin + tl.cumsum(keep.to(tl.int32), 0) - 1
    mask = keep & (idx < CAP)
    tl.store(Src + idx, tl.load(Neighbors + row, mask, 0), mask)
    tl.store(Dst + idx, i, mask)
    for axis in tl.static_range(3):
        tl.store(OutImages + idx * 3 + axis, tl.load(Images + row * 3 + axis, mask, 0), mask)


class ActiveVerletList:
    skin = 0.9

    def __init__(self, model, batch, *, cell_headroom=1.25):
        pos = batch['positions'].detach().contiguous()
        self.n = len(pos)
        self.cell_headroom = float(cell_headroom)
        self.periodic = 'cell' in batch
        # The only allocating topology discovery is at binding, to size both persistent buffers.
        outer = cell_list_edges(batch, model.cutoff + self.skin)
        edges, displacement, valid = edge_geometry(batch, outer)
        maximum = torch.bincount(edges[1], minlength=self.n).max().item()
        active = int((valid & (displacement.square().sum(-1) < (model.cutoff + 1.e-4) ** 2)).sum())
        self.capacity = max(128, math.ceil(active * 1.04 / 128) * 128)
        self.width = max(32, math.ceil((maximum * 1.15 + 4) / 16) * 16)
        self.cutoff = model.cutoff
        self.cell = (batch['cell'][0] if self.periodic else
                     torch.diag(pos.amax(0) - pos.amin(0) + 4 * (model.cutoff + self.skin))).contiguous()
        pbc = torch.full((3,), self.periodic, dtype=torch.bool, device=pos.device)
        self.origin = torch.empty(3, device=pos.device)
        self.local = torch.empty_like(pos)
        self.plan = SimpleNamespace(n=self.n, model=model, cell=self.cell, batch={'ptr': batch['ptr'], 'pbc': pbc})
        self._outer_buffers(self.width)
        self._edge_buffers(self.capacity)
        self.reference = torch.empty_like(pos)
        self._ref_cell = self.cell.detach().clone() if self.periodic else None
        self._cell_dirty = False
        self._updater_cell_stale = False
        self._pending_cell_np = None
        face = (1 / torch.linalg.vector_norm(self.updater.inverse_cell.double(), dim=0)).min().item()
        self._shift_bound = float(math.ceil(self.updater.cutoff / max(face, 1e-6)) + 1) if self.periodic else 0.0
        self.rebuilds = torch.zeros((), device=pos.device, dtype=torch.int64)
        self.rebuild(pos)
        self.select(pos)
        self.check()

    def _outer_buffers(self, width):
        self.width = self.plan.capacity = width
        device = self.cell.device
        self.plan.neighbors = torch.empty(self.n, width, device=device, dtype=torch.long)
        self.plan.shifts = torch.empty(self.n, width, 3, device=device, dtype=torch.int32)
        self.plan.counts = torch.empty(self.n, device=device, dtype=torch.int32)
        self.updater = NativeMatrixUpdater(self.plan, skin=self.skin, cell_headroom=self.cell_headroom)
        self.status = self.updater.status
        self.selected = torch.empty_like(self.plan.neighbors, dtype=torch.bool)
        self.counts = torch.empty_like(self.plan.counts)
        self.offsets = torch.empty_like(self.counts)
        self.scan = FixedExclusiveScan(self.counts, self.offsets)

    def _edge_buffers(self, capacity):
        self.capacity = capacity
        self.src = torch.zeros(capacity, device=self.cell.device, dtype=torch.long)
        self.dst = torch.zeros_like(self.src)
        self.images = torch.zeros(capacity, 3, device=self.cell.device, dtype=torch.int32)

    @torch.no_grad()
    def set_cell(self, cell):
        """Update the periodic cell in place without reallocating buffers or recapturing CUDA graphs."""
        if not self.periodic:
            raise ValueError('Cannot update cell on a non-periodic neighbor list')
        cell_np = np.asarray(cell, dtype=np.float64).reshape(3, 3)
        if not np.isfinite(cell_np).all() or float(np.linalg.det(cell_np)) <= 0:
            raise ValueError('The periodic cell must be finite with positive determinant')
        inv = np.linalg.inv(cell_np)
        faces = 1.0 / np.linalg.norm(inv, axis=0)
        face = float(faces.min())
        for axis in range(3):
            f_axis = float(faces[axis])
            bins = max(int(f_axis / self.updater.cutoff), 1)
            needed = 0 if bins == 1 and not self.updater.pbc_axes[axis] else math.ceil(self.updater.cutoff * bins / f_axis)
            if needed > self.updater.search_radius[axis]:
                raise ValueError(
                    f'The cell became too small for the neighbour search set up for it '
                    f'(axis {axis}: face distance {f_axis:.3f} A, cutoff plus skin {self.updater.cutoff:.3f} A)'
                )
        self.cell.copy_(torch.from_numpy(cell_np.astype(np.float32)))
        self._shift_bound = max(self._shift_bound, float(math.ceil(self.updater.cutoff / max(face, 1e-6)) + 1))
        self._cell_dirty = True
        self._updater_cell_stale = True
        self._pending_cell_np = cell_np.copy()

    @torch.no_grad()
    def set_cell_gpu(self, cell_tensor):
        """Zero-sync GPU cell update; defers host validation and Warp bin update until next rebuild."""
        if not self.periodic:
            raise ValueError('Cannot update cell on a non-periodic neighbor list')
        self.cell.copy_(cell_tensor.detach().to(device=self.cell.device, dtype=torch.float32).reshape(3, 3))
        self._cell_dirty = True
        self._updater_cell_stale = True
        self._pending_cell_np = None

    def _sync_updater_cell(self):
        if self._updater_cell_stale:
            cell_np = self._pending_cell_np
            if cell_np is None:
                cell_np = self.cell.detach().double().cpu().numpy().reshape(3, 3)
                self.set_cell(cell_np)
            self.updater.set_cell(cell_np)
            self._updater_cell_stale = False
            self._pending_cell_np = None

    @torch.no_grad()
    def recover_capacity(self, trial):
        """Grow from actual counted degrees, then reconstruct every edge at the rejected trial."""
        bits, max_degree, _, _ = self.status.tolist()
        if not bits or bits & ~(1 | 32):
            return False
        if bits & 1:
            self._outer_buffers(max(self.width+16, 16*math.ceil((1.15*max_degree+4)/16)))
            self.rebuild(trial)
            self.select(trial)
            bits = int(self.status[0])
        if bits == 32:
            required = int(self.counts.sum())
            self._edge_buffers(max(self.capacity+128, 128*math.ceil(required*1.04/128)))
        self.rebuild(trial)
        self.select(trial)
        self.check()
        return True

    def needs_rebuild(self, pos):
        max_d2 = (pos - self.reference).square().sum(-1).amax()
        if not self._cell_dirty:
            return max_d2 >= (self.skin * .5) ** 2
        cell_drift = (self.cell - self._ref_cell).norm(dim=-1).sum()
        margin = 0.5 * (self.skin - self._shift_bound * cell_drift)
        return (margin <= 0) | (max_d2 >= margin * margin)

    def step_ok(self, pos):
        """Single GPU bool: positions and cell are finite/valid and within the Verlet skin."""
        max_d2 = (pos - self.reference).square().sum(-1).amax()
        finite = torch.isfinite(pos).all()
        if not self._cell_dirty:
            return finite & (max_d2 < (self.skin * .5) ** 2)
        c = self.cell
        det_pos = (
            c[0, 0] * (c[1, 1] * c[2, 2] - c[1, 2] * c[2, 1])
            - c[0, 1] * (c[1, 0] * c[2, 2] - c[1, 2] * c[2, 0])
            + c[0, 2] * (c[1, 0] * c[2, 1] - c[1, 1] * c[2, 0])
        ) > 0
        cell_drift = (c - self._ref_cell).norm(dim=-1).sum()
        margin = 0.5 * (self.skin - self._shift_bound * cell_drift)
        return finite & det_pos & torch.isfinite(c).all() & (margin > 0) & (max_d2 < margin * margin)

    @torch.no_grad()
    def rebuild(self, pos):
        if self._updater_cell_stale:
            self._sync_updater_cell()
        source = pos
        if not self.periodic:
            torch.amin(pos, dim=0, out=self.origin)
            torch.sub(pos, self.origin, out=self.local)
            source = self.local
        self.updater.rebuild_gpu(source)
        self.reference.copy_(pos)
        if self.periodic:
            self._ref_cell.copy_(self.cell)
        self.rebuilds.add_(1)

    @torch.no_grad()
    def select(self, pos):
        # Clear padding every call; a shrinking active list leaves only zero self-edges in its tail.
        self.src.zero_()
        self.dst.zero_()
        self.images.zero_()
        tile = triton.next_power_of_2(self.width)
        _mark[(self.n,)](pos, self.cell, self.plan.neighbors, self.plan.shifts, self.selected, self.counts,
                         self.width, (self.cutoff + 1.e-4) ** 2, tile)
        self.scan()
        _pack[(self.n,)](self.selected, self.counts, self.offsets, self.plan.neighbors, self.plan.shifts,
                         self.src, self.dst, self.images, self.status, self.width, self.capacity, tile)

    def check(self):
        status = self.status.cpu().tolist()
        if status[0]:
            raise RuntimeError(f'Flagship neighbor list rejected the geometry (status {status}, active capacity {self.capacity})')
