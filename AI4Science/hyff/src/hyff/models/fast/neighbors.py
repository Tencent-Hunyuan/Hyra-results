"""Fixed neighbor matrices for the four fast-family interactions."""
import math
from types import SimpleNamespace

import numpy as np
import torch
import triton
import triton.language as tl
from triton.language.extra.cuda import libdevice

from hyff.graph import cell_list_edges, edge_geometry
from hyff.kernels.fused_messages import _geometry
from hyff.md.device.neighbor_matrix import NativeMatrixUpdater, _configuration_status, _prepare_positions


@triton.jit
def _minimum_image_rows(Position, Cell, Inverse, Neighbors, Shifts, Counts, Status,
                        N: tl.constexpr, K: tl.constexpr, R2: tl.constexpr,
                        B: tl.constexpr, PERIODIC: tl.constexpr):
    """Produce reciprocal directed rows in ascending atom order."""
    i = tl.program_id(0)
    j = tl.arange(0, B)
    dx = tl.load(Position + 3*j, j<N, 0.) - tl.load(Position + 3*i)
    dy = tl.load(Position + 3*j+1, j<N, 0.) - tl.load(Position + 3*i+1)
    dz = tl.load(Position + 3*j+2, j<N, 0.) - tl.load(Position + 3*i+2)
    if PERIODIC:
        sx = -libdevice.rint(dx*tl.load(Inverse) + dy*tl.load(Inverse+3) + dz*tl.load(Inverse+6))
        sy = -libdevice.rint(dx*tl.load(Inverse+1) + dy*tl.load(Inverse+4) + dz*tl.load(Inverse+7))
        sz = -libdevice.rint(dx*tl.load(Inverse+2) + dy*tl.load(Inverse+5) + dz*tl.load(Inverse+8))
        dx += sx*tl.load(Cell) + sy*tl.load(Cell+3) + sz*tl.load(Cell+6)
        dy += sx*tl.load(Cell+1) + sy*tl.load(Cell+4) + sz*tl.load(Cell+7)
        dz += sx*tl.load(Cell+2) + sy*tl.load(Cell+5) + sz*tl.load(Cell+8)
    else:
        sx, sy, sz = 0, 0, 0
    active = (j<N) & (j!=i) & (dx*dx + dy*dy + dz*dz < R2)
    count = tl.sum(active.to(tl.int32), 0)
    slot = tl.cumsum(active.to(tl.int32), 0) - 1
    selected, tail = active & (slot<K), (j>=count) & (j<K)
    edge, unused = i*K + slot, i*K + j
    tl.store(Neighbors+edge, j, selected)
    tl.store(Neighbors+unused, -1, tail)
    tl.store(Shifts+3*edge, sx, selected)
    tl.store(Shifts+3*edge+1, sy, selected)
    tl.store(Shifts+3*edge+2, sz, selected)
    for axis in tl.static_range(3):
        tl.store(Shifts+3*unused+axis, 0, tail)
    tl.store(Counts+i, tl.minimum(count,K))
    tl.atomic_max(Status+1, count, sem="relaxed")
    if count > K:
        tl.atomic_or(Status, 1)
        tl.atomic_add(Status+2, 1)


@triton.jit
def _sorted_reverse(Neighbors, Shifts, Counts, Reverse, Status,
                    K: tl.constexpr, B: tl.constexpr, LEVELS: tl.constexpr):
    """Find the reciprocal slot in the neighbor's sorted row and check its image."""
    i = tl.program_id(0)
    slot = tl.arange(0, B)
    active = slot < tl.load(Counts+i)
    edge = i*K+slot
    j = tl.load(Neighbors+edge, active, 0).to(tl.int32)
    end = tl.load(Counts+j, active, 0)
    left, right = tl.full((B,),0,tl.int32), end
    for _ in tl.static_range(LEVELS):
        middle = (left+right)//2
        search = active & (left<right)
        value = tl.load(Neighbors+j*K+middle, search, 0)
        left = tl.where(search & (value<i), middle+1, left)
        right = tl.where(search & (value>=i), middle, right)
    other = j*K+left
    present = active & (left<end)
    found = tl.load(Neighbors+other, present, -1)==i
    for axis in tl.static_range(3):
        a = tl.load(Shifts+3*edge+axis, active, 0)
        b = tl.load(Shifts+3*other+axis, present, 0)
        found &= a == -b
    if tl.sum((active & ~found).to(tl.int32),0)>0:
        tl.atomic_or(Status,32)
    tl.store(Reverse+edge, tl.where(active & found,other,-1), slot<K)


@triton.jit
def _reverse_images(Neighbors, Shifts, Reverse, Status, K: tl.constexpr,
                    BLOCK: tl.constexpr, B: tl.constexpr):
    i = tl.program_id(0)
    s = tl.program_id(1)*BLOCK + tl.arange(0, BLOCK)
    target = tl.arange(0, B)
    edge = i*K+s
    j = tl.load(Neighbors+edge, s < K, -1).to(tl.int32)
    active = j >= 0
    opposite = tl.maximum(j[:, None], 0)*K + target[None, :]
    m = active[:, None] & (target[None, :] < K)
    match = m & (tl.load(Neighbors+opposite, m, -1) == i)
    for axis in tl.static_range(3):
        shift = tl.load(Shifts+3*edge+axis, active, 0)
        reverse_shift = tl.load(Shifts+3*opposite+axis, m, 0)
        match &= shift[:, None] == -reverse_shift
    number = tl.sum(match.to(tl.int32), 1)
    valid = number == 1
    if tl.sum((active & ~valid).to(tl.int32), 0) > 0:
        tl.atomic_or(Status, 32)
    chosen = tl.max(tl.where(match, opposite, -1), 1)
    tl.store(Reverse+edge, tl.where(valid, chosen, -1), s < K)


@triton.jit
def _select_three_compact(P, Cell, Neighbors, Shifts, N0, S0, C0, N1, S1, C1,
                          N2, S2, C2, Status, K: tl.constexpr, B: tl.constexpr,
                          K0: tl.constexpr, K1: tl.constexpr, K2: tl.constexpr,
                          R0: tl.constexpr, R1: tl.constexpr, R2: tl.constexpr):
    i = tl.program_id(0)
    slot = tl.arange(0, B)
    neighbor, valid, r, _, _, _ = _geometry(P, Cell, Neighbors, Shifts, i, slot, K)
    for a in tl.static_range(3):
        if a == 0:
            out, images, counts, capacity, radius = N0, S0, C0, K0, R0
        elif a == 1:
            out, images, counts, capacity, radius = N1, S1, C1, K1, R1
        else:
            out, images, counts, capacity, radius = N2, S2, C2, K2, R2
        active = valid & (r < radius)
        count = tl.sum(active.to(tl.int32), 0)
        if count > capacity:
            tl.atomic_or(Status, 64)
        offset = tl.cumsum(active.to(tl.int32), 0) - 1
        selected = active & (offset < capacity)
        dst = i*capacity + offset
        tail = (slot >= count) & (slot < capacity)
        tl.store(out + dst, neighbor, selected)
        tl.store(out + i*capacity + slot, -1, tail)
        for axis in tl.static_range(3):
            shift = tl.load(Shifts + 3*(i*K + slot) + axis, active, 0)
            tl.store(images + 3*dst + axis, shift, selected)
            tl.store(images + 3*(i*capacity + slot) + axis, 0, tail)
        tl.store(counts + i, count)


def _matrix(n, capacity, device):
    return SimpleNamespace(capacity=capacity,
        neighbors=torch.empty(n, capacity, device=device, dtype=torch.int64),
        shifts=torch.empty(n, capacity, 3, device=device, dtype=torch.int32),
        counts=torch.empty(n, device=device, dtype=torch.int32))


class FastMatrixUpdater:
    """One cell-list build and one geometry pass for all three inner cutoffs."""

    def __init__(self, model, batch, skin=1.5, *, cell_headroom=1.25):
        self.skin = float(skin)
        self.cell_headroom = float(cell_headroom)
        p = batch["positions"].detach().contiguous()
        self.batch = {key: value for key,value in batch.items() if key != "positions"}
        self.n = len(p)
        self.radii = tuple(float(r) for r in model.layer_cutoffs[:3])
        self.periodic = "cell" in batch
        outer = cell_list_edges(batch, model.cutoff + self.skin)
        edges, disp, valid = edge_geometry(batch, outer)
        distance = disp.double().square().sum(-1)
        def width(mask):
            degree = int(torch.bincount(edges[1, mask], minlength=self.n).max())
            return max(8, math.ceil((degree * 1.25 + 4) / 8) * 8)
        plan = _matrix(self.n, width(valid), p.device)
        self.cell = (batch["cell"][0] if self.periodic else
                     torch.diag(p.amax(0) - p.amin(0) + 4 * (model.cutoff + self.skin))).contiguous()
        if self.periodic:
            self.batch["cell"] = self.cell.unsqueeze(0)
        plan.cell, plan.n, plan.model = self.cell, self.n, model
        plan.batch = {"ptr": batch["ptr"], "pbc": torch.full((3,), self.periodic, device=p.device, dtype=torch.bool)}
        if not self.periodic:
            self.origin = p.new_empty(3)
            self.local_positions = torch.empty_like(p)
        self.outer = plan
        self.updater = NativeMatrixUpdater(plan, skin=self.skin, cell_headroom=self.cell_headroom)
        self.status = self.updater.status
        self.local = [_matrix(self.n, min(plan.capacity, width(valid & (distance < (r + 1.e-4) ** 2))), p.device)
                      for r in self.radii]
        self.reference = torch.empty_like(p)
        self._ref_cell = self.cell.detach().clone() if self.periodic else None
        self._cell_dirty = False
        self._updater_cell_stale = False
        self._pending_cell_np = None
        self.rebuilds = torch.zeros((), device=p.device, dtype=torch.int64)
        self.reverse = torch.empty_like(plan.neighbors, dtype=torch.int32)
        face = (1 / torch.linalg.vector_norm(self.updater.inverse_cell.double(), dim=0)).min().item()
        self._shift_bound = float(math.ceil(self.updater.cutoff / max(face, 1e-6)) + 1) if self.periodic else 0.0
        # A ball smaller than half every face spacing fits inside a fractional
        # half-cell along every reciprocal axis, including in a skew cell.
        self.direct = self.n <= 4096 and (not self.periodic or 2 * self.updater.cutoff + 1.e-3 < face)
        self.rebuild(p)
        self.select(p)
        self.check()

    def view(self, cutoff):
        for radius, plan in zip(self.radii, self.local):
            if cutoff <= radius:
                return plan
        return self.outer

    @torch.no_grad()
    def set_cell(self, cell):
        """Update the periodic cell in place without reallocating buffers or recapturing CUDA graphs."""
        if not self.periodic:
            raise ValueError("Cannot update cell on a non-periodic neighbor list")
        cell_np = np.asarray(cell, dtype=np.float64).reshape(3, 3)
        if not np.isfinite(cell_np).all() or float(np.linalg.det(cell_np)) <= 0:
            raise ValueError("The periodic cell must be finite with positive determinant")
        inv = np.linalg.inv(cell_np)
        faces = 1.0 / np.linalg.norm(inv, axis=0)
        face = float(faces.min())
        if self.direct and not (2 * self.updater.cutoff + 1.e-3 < face):
            raise ValueError(
                f"Cell face spacing {face:.3f} A shrank below direct-image threshold "
                f"{2 * self.updater.cutoff:.3f} A; rebind required"
            )
        for axis in range(3):
            f_axis = float(faces[axis])
            bins = max(int(f_axis / self.updater.cutoff), 1)
            needed = 0 if bins == 1 and not self.updater.pbc_axes[axis] else math.ceil(self.updater.cutoff * bins / f_axis)
            if needed > self.updater.search_radius[axis]:
                raise ValueError(
                    f"The cell became too small for the neighbour search set up for it "
                    f"(axis {axis}: face distance {f_axis:.3f} A, cutoff plus skin {self.updater.cutoff:.3f} A)"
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
            raise ValueError("Cannot update cell on a non-periodic neighbor list")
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

    def needs_rebuild(self, p):
        max_d2 = (p - self.reference).square().sum(-1).amax()
        if not self._cell_dirty:
            return max_d2 >= (self.skin * .5) ** 2
        cell_drift = (self.cell - self._ref_cell).norm(dim=-1).sum()
        margin = 0.5 * (self.skin - self._shift_bound * cell_drift)
        return (margin <= 0) | (max_d2 >= margin * margin)

    def step_ok(self, p):
        """Single GPU bool: positions and cell are finite/valid and within the Verlet skin."""
        max_d2 = (p - self.reference).square().sum(-1).amax()
        finite = torch.isfinite(p).all()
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
    def recover_capacity(self, trial):
        bits = int(self.status[0])
        if not bits or bits & ~(1 | 32 | 64):
            return False
        if bits & 1:
            # The native full-degree counter identified a truncated outer list. Rediscover only
            # on this rejected geometry, before evaluating any force with its new storage.
            replacement = FastMatrixUpdater(
                self.outer.model, dict(self.batch, positions=trial), self.skin, cell_headroom=self.cell_headroom
            )
            replacement.rebuilds.add_(self.rebuilds)
            self.__dict__.update(vars(replacement))
            return True
        if bits != 64:
            return False
        for i, view in enumerate(self.local):
            maximum = int(view.counts.max())
            if maximum > view.capacity:
                width = min(self.outer.capacity, 8*math.ceil((maximum*1.25+4)/8))
                self.local[i] = _matrix(self.n, width, trial.device)
        self.rebuild(trial)
        self.select(trial)
        self.check()
        return True

    @torch.no_grad()
    def rebuild(self, p):
        if self._updater_cell_stale:
            self._sync_updater_cell()
        plan = self.outer
        source = p
        if not self.periodic:
            torch.amin(p, dim=0, out=self.origin)
            torch.sub(p, self.origin, out=self.local_positions)
            source = self.local_positions
        updater = self.updater
        tile = triton.next_power_of_2(plan.capacity)
        if self.direct:
            _configuration_status[(1,)](updater.current_cell, updater.fixed_cell, updater.current_pbc,
                                          updater.fixed_pbc, self.status, num_warps=1)
            _prepare_positions[(triton.cdiv(self.n,128),)](source, updater.positions, updater.inverse_cell,
                self.status, self.n, updater.fractional_limit, 128, num_warps=4)
            _minimum_image_rows[(self.n,)](updater.positions, self.cell, updater.inverse_cell,
                plan.neighbors, plan.shifts, plan.counts, self.status, self.n, plan.capacity,
                updater.cutoff**2, triton.next_power_of_2(max(self.n,plan.capacity)), self.periodic,
                num_warps=4, enable_fp_fusion=False)
            _sorted_reverse[(self.n,)](plan.neighbors, plan.shifts, plan.counts, self.reverse, self.status,
                                       plan.capacity, tile, plan.capacity.bit_length())
        else:
            updater.rebuild_gpu(source)
            _reverse_images[(self.n, triton.cdiv(plan.capacity, 8))](
                plan.neighbors, plan.shifts, self.reverse, self.status, plan.capacity, 8, tile)
        self.reference.copy_(p)
        if self.periodic:
            self._ref_cell.copy_(self.cell)
        self.rebuilds.add_(1)

    @torch.no_grad()
    def select(self, p):
        plan = self.outer
        _select_three_compact[(self.n,)](p, self.cell, plan.neighbors, plan.shifts,
            *(t for view in self.local for t in (view.neighbors, view.shifts, view.counts)),
            self.status, plan.capacity, triton.next_power_of_2(plan.capacity),
            *(v.capacity for v in self.local), *(r + 1.e-4 for r in self.radii))

    def check(self):
        self.updater.checked_status()
