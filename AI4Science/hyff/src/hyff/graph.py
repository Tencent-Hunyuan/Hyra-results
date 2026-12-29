from __future__ import annotations

from dataclasses import dataclass
import importlib.util  # required before importing nvalchemiops 0.3.1
import math

import torch


NEIGHBOR_BACKEND_VERSION = "growing_spatial_bins_v2_shared_cell_geometry"


@torch.no_grad()
def dense_reference_edges(batch: dict, cutoff: float, block_size: int = 256) -> torch.Tensor:
    """Small-system nonperiodic O(N^2) correctness reference.

    Edges are directed sender -> receiver. Distinct physical samples never interact.
    The block size changes memory use only, not which interactions are modeled.
    """
    positions = batch["positions"].detach()
    sample = batch["batch"]
    n_atoms = len(positions)
    columns = torch.arange(n_atoms, device=positions.device)
    edges = []
    for begin in range(0, n_atoms, block_size):
        end = min(begin + block_size, n_atoms)
        displacement = positions[begin:end, None] - positions[None]
        distance2 = displacement.square().sum(-1)
        rows = torch.arange(begin, end, device=positions.device)
        keep = (distance2 < cutoff * cutoff) & (rows[:, None] != columns[None])
        keep &= sample[begin:end, None] == sample[None]
        receiver, sender = torch.where(keep)
        edges.append(torch.stack((sender, receiver + begin)))
    return torch.cat(edges, dim=1)


@dataclass
class PeriodicEdges:
    """Directed sender -> receiver with a lattice translation of the sender.

    Nonzero self images are physical neighbors; zero self images are reserved
    for inactive padding. Unit shifts remain integers even when a cell changes.
    """

    edge_index: torch.Tensor
    unit_shifts: torch.Tensor

    @property
    def shape(self):
        return self.edge_index.shape


def edge_geometry(batch, graph):
    edges = graph.edge_index if isinstance(graph, PeriodicEdges) else graph
    sender, receiver = edges
    displacement = batch["positions"][sender] - batch["positions"][receiver]
    valid = sender != receiver
    if isinstance(graph, PeriodicEdges):
        displacement = displacement + lattice_translation(batch,graph.unit_shifts,receiver,displacement.dtype)
        valid = valid | (graph.unit_shifts != 0).any(-1)
    return edges, displacement, valid


def lattice_translation(batch,unit_shifts,receiver,dtype):
    if torch.is_autocast_enabled():
        with torch.autocast(device_type=batch["cell"].device.type, enabled=False):
            return lattice_translation(batch, unit_shifts, receiver, dtype)
    shifts=unit_shifts.to(dtype)
    if len(batch["ptr"])==2:
        # A physical MD box has one cell. Broadcasting it to millions of 3x3
        # matrices costs both memory and a pathological batched GEMV launch.
        # This shared matrix product keeps exact fixed-shift cell gradients.
        return shifts@batch["cell"][0]
    cells=batch["cell"][batch["batch"][receiver]]
    return torch.einsum("ei,eij->ej",shifts,cells)


@torch.no_grad()
def cell_list_edges(batch: dict, cutoff: float, initial_capacity: int | None = None):
    """GPU spatial cells with checked capacity, O(N + E) at bounded density.

    The library records the actual degree even when its buffer overflows. We
    retry with sufficient capacity before converting to COO; no edge is dropped.
    The spatial-bin budget grows with atom count, so a single growing physical
    system cannot run into the library's fixed 8192-bin default.
    Allocation, count synchronization, retries and COO conversion are included
    in callers' construction time. On the CPU and AMD (ROCm) GPUs, neighbor_pairs
    (numpy binning) is used because nvalchemiops/Warp supports NVIDIA CUDA only.
    """
    from hyff._device import is_nvidia_cuda

    positions = batch["positions"].detach().contiguous()
    periodic = "pbc" in batch and bool(batch["pbc"].any())
    if not is_nvidia_cuda(positions.device):
        return _cpu_cell_list_edges(batch, cutoff, periodic)
    from nvalchemiops.torch.neighbors import neighbor_list
    from nvalchemiops.torch.neighbors.cell_list import estimate_cell_list_sizes
    from nvalchemiops.torch.neighbors.batch_cell_list import estimate_batch_cell_list_sizes
    from nvalchemiops.torch.neighbors.neighbor_utils import (
        allocate_cell_list, get_neighbor_list_from_neighbor_matrix,
    )

    multiple = len(batch["ptr"]) > 2
    kwargs = {"method": "batch_cell_list" if multiple else "cell_list"}
    if multiple:
        kwargs.update(batch_idx=batch["batch"].int(), batch_ptr=batch["ptr"].int())
    if periodic:
        kwargs.update(cell=batch["cell"].detach().contiguous(), pbc=batch["pbc"].contiguous())
    else:
        # Version 0.3.1's convenience wrapper uses an int32 scatter index in
        # its batched bounding-box branch. Construct bounds with int64 here.
        groups = len(batch["ptr"]) - 1
        index = batch["batch"][:, None].expand_as(positions)
        lower = positions.new_full((groups, 3), float("inf")).scatter_reduce_(0, index, positions, reduce="amin")
        upper = positions.new_full((groups, 3), -float("inf")).scatter_reduce_(0, index, positions, reduce="amax")
        positions = (positions - lower[batch["batch"]]).contiguous()
        kwargs.update(cell=torch.diag_embed(upper - lower + 0.1 * cutoff),
                      pbc=torch.zeros((groups, 3), dtype=torch.bool, device=positions.device))
    # Passing every spatial buffer avoids the high-level wrapper's fixed bin
    # cap. The estimator still allocates only the bins the geometry requires.
    # A constant cap would eventually grow occupancy and approach all-pair
    # search, even at fixed density and cutoff.
    estimate = estimate_batch_cell_list_sizes if multiple else estimate_cell_list_sizes
    # The single-system estimator's Warp kernel expects a one-dimensional PBC
    # array, unlike the batched estimator (and despite its public docstring).
    estimate_pbc = kwargs["pbc"] if multiple else kwargs["pbc"].squeeze(0)
    total_cells, search_radius = estimate(
        kwargs["cell"], estimate_pbc, cutoff, max_nbins=max(8192, len(positions)),
    )
    storage = allocate_cell_list(len(positions), total_cells, search_radius, positions.device)
    kwargs.update(zip((
        "cells_per_dimension", "neighbor_search_radius", "atom_periodic_shifts",
        "atom_to_cell_mapping", "atoms_per_cell_count", "cell_atom_start_indices", "cell_atom_list",
    ), storage))
    capacity = initial_capacity or max(32, int(math.ceil(0.15 * 4 * math.pi / 3 * cutoff**3 / 32)) * 32)
    while True:
        matrix, counts, shifts = neighbor_list(positions, cutoff, max_neighbors=capacity, **kwargs)
        required = int(counts.max()) if len(counts) else 0
        if required <= capacity:
            break
        capacity = max(capacity * 2, ((required + 31) // 32) * 32)
        del matrix, counts, shifts
    native_edges, _, native_shifts = get_neighbor_list_from_neighbor_matrix(
        matrix, num_neighbors=counts, neighbor_shift_matrix=shifts,
        fill_value=len(positions),
    )
    # The library's row is central i and column is neighbor j. Our convention
    # is sender j -> receiver i; unit shifts translate j, so their sign stays.
    edges = native_edges.flip(0).long()
    return PeriodicEdges(edges, native_shifts) if periodic else edges


_BIN_OFFSETS = None


def neighbor_pairs(positions, cutoff, cell=None, pbc=(False, False, False)):
    """All pairs closer than ``cutoff`` on the CPU (numpy): receiver ``i``, sender ``j`` and integer
    lattice shift ``S`` with displacement ``x[j] - x[i] + S @ cell``.

    Periodic axes may be any length, including cells shorter than the cutoff (several images). Atoms
    are wrapped into the cell, periodic images within the cutoff of the cell are generated, and the
    pairs are found by binning at the cutoff length (O(N) at fixed density). The self pair with a zero
    shift is excluded; pairs are sorted by (i, j, S).
    """
    import numpy as np
    global _BIN_OFFSETS
    x = np.asarray(positions, dtype=np.float64).reshape(-1, 3)
    n = len(x)
    pbc = np.asarray(pbc, dtype=bool).reshape(3)
    empty = (np.zeros(0, np.int64), np.zeros(0, np.int64), np.zeros((0, 3), np.int64))
    if n == 0:
        return empty
    if not (np.isfinite(cutoff) and cutoff > 0):
        raise ValueError('cutoff must be positive')
    if pbc.any():
        cell = np.asarray(cell, dtype=np.float64).reshape(3, 3)
        volume = abs(float(np.linalg.det(cell)))
        if not np.isfinite(cell).all() or volume <= 0:
            raise ValueError('A periodic cell must be finite with nonzero volume')
        frac = x @ np.linalg.inv(cell)
        s0 = np.where(pbc, np.floor(frac), 0.).astype(np.int64)
        frac = frac - s0
        receivers = frac @ cell
        # Distance between lattice planes along each axis: |det| / |a_j x a_k|.
        heights = volume / np.linalg.norm(np.cross(cell[[1, 2, 0]], cell[[2, 0, 1]]), axis=1)
        reach = np.where(pbc, np.ceil(cutoff / heights), 0).astype(np.int64)
        grids = np.meshgrid(*[np.arange(-r, r + 1) for r in reach], indexing='ij')
        images = np.stack(grids, -1).reshape(-1, 3)
        margin = cutoff / heights
        inside = np.ones((len(images), n), dtype=bool)
        for axis in np.flatnonzero(pbc):
            f = frac[None, :, axis] + images[:, None, axis]
            inside &= (f >= -margin[axis]) & (f <= 1 + margin[axis])
        image_index, sender_atom = np.nonzero(inside)
        sender_shift = images[image_index]
        senders = receivers[sender_atom] + sender_shift @ cell
    else:
        s0 = np.zeros((n, 3), np.int64)
        receivers = senders = x
        sender_atom = np.arange(n)
        sender_shift = np.zeros((n, 3), np.int64)
    lower = np.minimum(senders.min(0), receivers.min(0))
    bins_s = np.floor((senders - lower) / cutoff).astype(np.int64)
    bins_r = np.floor((receivers - lower) / cutoff).astype(np.int64)
    dims = np.maximum(bins_s.max(0), bins_r.max(0)) + 1
    key = (bins_s[:, 0] * dims[1] + bins_s[:, 1]) * dims[2] + bins_s[:, 2]
    order = np.argsort(key, kind='stable')
    sorted_key = key[order]
    if _BIN_OFFSETS is None:
        _BIN_OFFSETS = np.stack(np.meshgrid(*[np.arange(-1, 2)] * 3, indexing='ij'), -1).reshape(-1, 3)
    found_i, found_s = [], []
    for offset in _BIN_OFFSETS:
        neighbor = bins_r + offset
        valid = ((neighbor >= 0) & (neighbor < dims)).all(1)
        k = (neighbor[:, 0] * dims[1] + neighbor[:, 1]) * dims[2] + neighbor[:, 2]
        start = np.searchsorted(sorted_key, k, 'left')
        count = np.where(valid, np.searchsorted(sorted_key, k, 'right') - start, 0)
        total = int(count.sum())
        if not total:
            continue
        receiver = np.repeat(np.arange(n), count)
        first = np.repeat(np.cumsum(count) - count, count)
        sender = order[np.repeat(start, count) + np.arange(total) - first]
        d = senders[sender] - receivers[receiver]
        keep = np.einsum('ij,ij->i', d, d) < cutoff * cutoff
        keep &= ~((sender_atom[sender] == receiver) & (sender_shift[sender] == 0).all(1))
        found_i.append(receiver[keep])
        found_s.append(sender[keep])
    if not found_i:
        return empty
    i = np.concatenate(found_i)
    sender = np.concatenate(found_s)
    j = sender_atom[sender]
    shift = sender_shift[sender] - s0[j] + s0[i]
    order = np.lexsort((shift[:, 2], shift[:, 1], shift[:, 0], j, i))
    return i[order], j[order], shift[order]


def _cpu_cell_list_edges(batch, cutoff, periodic):
    import numpy as np

    ptr = batch["ptr"].cpu().numpy()
    positions = batch["positions"].detach().cpu().numpy()
    parts, shifts = [], []
    for g, (a, b) in enumerate(zip(ptr[:-1], ptr[1:])):
        pbc = batch["pbc"][g].cpu().numpy() if periodic else np.zeros(3, bool)
        cell = batch["cell"][g].detach().cpu().numpy() if periodic else None
        i, j, s = neighbor_pairs(positions[a:b], cutoff, cell, pbc)
        parts.append(np.stack((j + a, i + a)))
        shifts.append(s)
    edges = torch.as_tensor(np.concatenate(parts, axis=1), dtype=torch.long, device=batch["positions"].device)
    if periodic:
        return PeriodicEdges(edges, torch.as_tensor(np.concatenate(shifts), dtype=torch.int32, device=edges.device))
    return edges


@torch.no_grad()
def radius_edges(batch: dict, cutoff: float, block_size: int = 256, method="auto"):
    periodic = "pbc" in batch and bool(batch["pbc"].any())
    if method == "dense" and periodic:
        raise ValueError("The dense reference is nonperiodic; use the cell list for periodic images")
    if method == "cell_list" or periodic or (method == "auto" and len(batch["positions"]) >= 2048):
        return cell_list_edges(batch, cutoff)
    if method not in ("auto", "dense"):
        raise ValueError(method)
    return dense_reference_edges(batch, cutoff, block_size)


class NeighborCache:
    """Checked Verlet cache; periodic trajectories use unwrapped coordinates."""

    def __init__(self, cutoff: float, skin: float = 0.6):
        if skin <= 0:
            raise ValueError("skin must be positive")
        self.cutoff, self.skin = cutoff, skin
        self.reference = None
        self.edges = None
        self.signature = None
        self.rebuilds = 0
        self.cell = None

    @torch.no_grad()
    def get(self, batch: dict) -> torch.Tensor:
        if len(batch["ptr"]) != 2:
            raise ValueError("An MD neighbor cache requires one physical sample")
        signature = (tuple(batch["positions"].shape), batch["positions"].device)
        if self.signature is not None and signature != self.signature:
            raise ValueError("A neighbor cache belongs to one fixed system")
        # A switch between periodic and isolated (same atom count) also invalidates the edges.
        cell_changed = ("cell" in batch) != (self.cell is not None) or (
            "cell" in batch and not torch.equal(self.cell, batch["cell"]))
        moved = cell_changed or self.reference is None or bool(
            (batch["positions"] - self.reference).square().sum(-1).max() > (self.skin / 2) ** 2
        )
        if moved:
            self.edges = radius_edges(batch, self.cutoff + self.skin)
            self.reference = batch["positions"].detach().clone()
            self.signature = signature
            self.cell = batch["cell"].detach().clone() if "cell" in batch else None
            self.rebuilds += 1
        return self.edges


EV_A3_TO_GPA = 160.2176634


def voigt_to_tensor(voigt):
    """Convert ASE Voigt stress/virial ``(..., 6)`` ``[xx, yy, zz, yz, xz, xy]`` to symmetric ``(..., 3, 3)``."""
    import numpy as np
    if isinstance(voigt, torch.Tensor):
        if voigt.shape[-1] != 6:
            raise ValueError(f"Expected last dimension 6 for Voigt vector, got {tuple(voigt.shape)}")
        xx, yy, zz, yz, xz, xy = voigt.unbind(-1)
        row0 = torch.stack((xx, xy, xz), dim=-1)
        row1 = torch.stack((xy, yy, yz), dim=-1)
        row2 = torch.stack((xz, yz, zz), dim=-1)
        return torch.stack((row0, row1, row2), dim=-2)
    arr = np.asarray(voigt, dtype=np.float64)
    if arr.shape[-1] != 6:
        raise ValueError(f"Expected last dimension 6 for Voigt vector, got {arr.shape}")
    out = np.empty(arr.shape[:-1] + (3, 3), dtype=arr.dtype)
    out[..., 0, 0] = arr[..., 0]
    out[..., 1, 1] = arr[..., 1]
    out[..., 2, 2] = arr[..., 2]
    out[..., 1, 2] = out[..., 2, 1] = arr[..., 3]
    out[..., 0, 2] = out[..., 2, 0] = arr[..., 4]
    out[..., 0, 1] = out[..., 1, 0] = arr[..., 5]
    return out


def tensor_to_voigt(tensor):
    """Convert symmetric ``(..., 3, 3)`` stress/virial tensor to ASE Voigt ``(..., 6)`` ``[xx, yy, zz, yz, xz, xy]``."""
    import numpy as np
    if isinstance(tensor, torch.Tensor):
        if tensor.shape[-2:] != (3, 3):
            raise ValueError(f"Expected trailing (3, 3) shape, got {tuple(tensor.shape)}")
        sym = 0.5 * (tensor + tensor.transpose(-1, -2))
        return torch.stack(
            (sym[..., 0, 0], sym[..., 1, 1], sym[..., 2, 2], sym[..., 1, 2], sym[..., 0, 2], sym[..., 0, 1]),
            dim=-1,
        )
    arr = np.asarray(tensor, dtype=np.float64)
    if arr.shape[-2:] != (3, 3):
        raise ValueError(f"Expected trailing (3, 3) shape, got {arr.shape}")
    sym = 0.5 * (arr + np.swapaxes(arr, -1, -2))
    return np.stack(
        (sym[..., 0, 0], sym[..., 1, 1], sym[..., 2, 2], sym[..., 1, 2], sym[..., 0, 2], sym[..., 0, 1]),
        axis=-1,
    )


def _cell_volume(cell_or_volume):
    import numpy as np
    if isinstance(cell_or_volume, torch.Tensor):
        if cell_or_volume.ndim >= 2 and cell_or_volume.shape[-2:] == (3, 3):
            vol = torch.linalg.det(cell_or_volume.double()).abs()
        else:
            vol = cell_or_volume.double().abs()
        if bool((vol <= 0).any()):
            raise ValueError("Cell volume must be positive")
        return vol
    arr = np.asarray(cell_or_volume, dtype=np.float64)
    vol = np.abs(np.linalg.det(arr)) if (arr.ndim >= 2 and arr.shape[-2:] == (3, 3)) else np.abs(arr)
    if np.any(vol <= 0):
        raise ValueError("Cell volume must be positive")
    return vol


def stress_to_virial(stress, cell_or_volume):
    """Convert ASE stress ``sigma = +(1/V) dE/depsilon`` (eV/A^3) to virial ``W = -V * sigma`` (eV).

    Accepts either Voigt ``(..., 6)`` or tensor ``(..., 3, 3)`` stress and a cell ``(..., 3, 3)`` or volume.
    """
    vol = _cell_volume(cell_or_volume)
    if isinstance(stress, torch.Tensor):
        v = torch.as_tensor(vol, dtype=stress.dtype, device=stress.device)
        while v.ndim < stress.ndim:
            v = v.unsqueeze(-1)
        return -stress * v
    import numpy as np
    arr = np.asarray(stress, dtype=np.float64)
    v = np.asarray(vol, dtype=np.float64)
    while v.ndim < arr.ndim:
        v = v[..., None]
    return -arr * v


def virial_to_stress(virial, cell_or_volume):
    """Convert virial ``W = -dE/depsilon`` (eV) to ASE stress ``sigma = -W / V`` (eV/A^3).

    Accepts either Voigt ``(..., 6)`` or tensor ``(..., 3, 3)`` virial and a cell ``(..., 3, 3)`` or volume.
    """
    vol = _cell_volume(cell_or_volume)
    if isinstance(virial, torch.Tensor):
        v = torch.as_tensor(vol, dtype=virial.dtype, device=virial.device)
        while v.ndim < virial.ndim:
            v = v.unsqueeze(-1)
        return -virial / v
    import numpy as np
    arr = np.asarray(virial, dtype=np.float64)
    v = np.asarray(vol, dtype=np.float64)
    while v.ndim < arr.ndim:
        v = v[..., None]
    return -arr / v


def _eval_model_energy(model, batch_inputs: dict, edges):
    if hasattr(model, "energy"):
        if (
            torch.is_autocast_enabled()
            and getattr(model, "architecture", None) == "hyff_custom_potential"
            and getattr(type(model).energy, "__qualname__", "") == "CustomPotential.energy"
        ):
            inp = dict(batch_inputs)
            if isinstance(edges, PeriodicEdges):
                inp["edge_index"] = edges.edge_index
                inp["shifts"] = lattice_translation(
                    inp, edges.unit_shifts, edges.edge_index[1], inp["positions"].dtype,
                )
            else:
                inp["edge_index"] = edges
            raw_e = model(inp)
            with torch.autocast(device_type=inp["positions"].device.type, enabled=False):
                graph_energy = raw_e.double()
                if getattr(model, "element_offset", None) is not None:
                    atom_offsets = model.element_offset(inp["atomic_numbers"]).squeeze(-1).double()
                    offset_sum = graph_energy.new_zeros(graph_energy.shape)
                    offset_sum.index_add_(0, inp["batch"], atom_offsets)
                    graph_energy = graph_energy + offset_sum
                from hyff.weights import add_energy_reference
                return add_energy_reference(model, graph_energy, inp["atomic_numbers"], inp["batch"])
        return model.energy(batch_inputs, edges)

    inp = dict(batch_inputs)
    if isinstance(edges, PeriodicEdges):
        inp["edge_index"] = edges.edge_index
        inp["shifts"] = lattice_translation(
            inp, edges.unit_shifts, edges.edge_index[1], inp["positions"].dtype,
        )
        inp["edge_valid"] = (
            (edges.edge_index[0] != edges.edge_index[1]) | (edges.unit_shifts != 0).any(-1)
        )
    else:
        inp["edge_index"] = edges
        inp.pop("shifts", None)
    graph_energy = model(inp)
    from hyff.weights import add_energy_reference
    return add_energy_reference(model, graph_energy, inp["atomic_numbers"], inp["batch"])


def energy_forces(model, batch: dict, edges=None, create_graph: bool = False):
    positions = batch["positions"]
    if not positions.requires_grad:
        positions = positions.detach().requires_grad_(True)
    inputs = {**batch, "positions": positions}
    with torch.enable_grad():
        energy = _eval_model_energy(model, inputs, edges)
        grad = torch.autograd.grad(energy.sum(), positions, create_graph=create_graph, allow_unused=True)[0]
        force = -grad if grad is not None else torch.zeros_like(positions)
    return energy, force


def energy_forces_stress(
    model, batch: dict, edges=None, create_graph: bool = False, *, return_tensor_stress: bool = False,
):
    """Conservative energy (eV), forces (eV/A), and stress (eV/A^3) via symmetric strain autograd.

    Convention: ``sigma = +(1/V) dE/depsilon`` (ASE / ``calculate_numerical_stress`` convention,
    virial ``W = -V * sigma``). By default returns ASE Voigt stress of shape ``(n_graphs, 6)``
    ordered ``[xx, yy, zz, yz, xz, xy]``; set ``return_tensor_stress=True`` for full symmetric
    ``(n_graphs, 3, 3)`` stress tensors (TorchSim convention). Non-periodic batches return
    ``stress = None`` (or zero ``(n_graphs, 3, 3)`` when ``return_tensor_stress=True``).
    Mixed batches mask non-periodic graphs to zero stress.
    """
    n_graphs = len(batch["ptr"]) - 1
    periodic = "cell" in batch and "pbc" in batch and bool(batch["pbc"].any())
    if edges is None:
        edges = radius_edges(batch, float(model.cutoff))

    if not periodic:
        positions = batch["positions"]
        if not positions.requires_grad:
            positions = positions.detach().requires_grad_(True)
        inputs = {**batch, "positions": positions}
        with torch.enable_grad():
            energy = _eval_model_energy(model, inputs, edges)
            grad_pos = torch.autograd.grad(
                energy.sum(), positions, create_graph=create_graph, allow_unused=True,
            )[0]
        forces = -grad_pos if grad_pos is not None else torch.zeros_like(positions)
        if return_tensor_stress:
            return energy, forces, positions.new_zeros((n_graphs, 3, 3))
        return energy, forces, None

    positions = batch["positions"]
    if not positions.requires_grad:
        positions = positions.detach().requires_grad_(True)
    base_cell = batch["cell"].detach()
    strain = torch.zeros_like(base_cell, requires_grad=True)
    dev_type = positions.device.type
    graph_periodic = batch["pbc"].any(dim=-1)
    with torch.enable_grad():
        with torch.autocast(device_type=dev_type, enabled=False):
            sym_strain = 0.5 * (strain + strain.transpose(-1, -2))
            strained_pos = positions + torch.einsum("ni,nij->nj", positions, sym_strain[batch["batch"]])
            strained_cell = base_cell + torch.matmul(base_cell, sym_strain)
        strained_batch = {**batch, "positions": strained_pos, "cell": strained_cell}
        energy = _eval_model_energy(model, strained_batch, edges)
        grad_pos, grad_strain = torch.autograd.grad(
            energy.sum(), (positions, strain), create_graph=create_graph, allow_unused=True,
        )
        with torch.autocast(device_type=dev_type, enabled=False):
            forces = -grad_pos if grad_pos is not None else torch.zeros_like(positions)
            dE_deps = grad_strain if grad_strain is not None else torch.zeros_like(strain)
            dE_deps = 0.5 * (dE_deps + dE_deps.transpose(-1, -2))
            volume = torch.linalg.det(base_cell.double()).abs().clamp_min(1e-12)
            stress_3x3 = dE_deps / volume.to(dE_deps.dtype)[:, None, None]
            if not bool(graph_periodic.all()):
                stress_3x3 = stress_3x3 * graph_periodic.to(stress_3x3.dtype)[:, None, None]
            if return_tensor_stress:
                stress = stress_3x3
            else:
                stress = tensor_to_voigt(stress_3x3)
    return energy, forces, stress
