"""Compile the trained radial maps and directed-pair energies on a CPU."""
from copy import deepcopy
from dataclasses import dataclass, replace
import math

import torch
from torch.nn import functional as F

from hyff.kernels.quintic import QuinticTable
from hyff.models.next_mol_lr import COULOMB_EV_A
from .model import FastPotential


@dataclass(frozen=True)
class SpeciesQuinticBank:
    coefficients: torch.Tensor
    cutoff: float
    lower: float
    intervals: int
    output_width: int
    pair_count: int
    inner_coefficients: torch.Tensor | None = None
    split: float | None = None
    switch: str = "c2"

    def to(self, device, dtype=torch.float32):
        return replace(self, coefficients=self.coefficients.to(device=device, dtype=dtype))


@dataclass(frozen=True)
class FastTableBundle:
    species_z: torch.Tensor
    species_index: torch.Tensor
    pair_lookup: torch.Tensor
    block_banks: tuple[SpeciesQuinticBank, ...]
    pair_table: QuinticTable
    zbl_table: QuinticTable
    pair_radius: float
    local_radii: tuple[float, ...]
    fp32_bytes_per_pair: int

    def to(self, device, dtype=torch.float32):
        """Move coefficient arrays together while preserving integral lookup types."""
        def move_table(table):
            moved = QuinticTable(table.coefficients.to(device=device, dtype=dtype), table.cutoff, table.lower)
            if table.inner_zbl is not None:
                moved.inner_zbl = table.inner_zbl.to(device=device, dtype=dtype)
                moved.factored_zbl = True
            return moved

        return replace(self, species_z=self.species_z.to(device), species_index=self.species_index.to(device),
                       pair_lookup=self.pair_lookup.to(device), block_banks=tuple(b.to(device, dtype) for b in self.block_banks),
                       pair_table=move_table(self.pair_table), zbl_table=move_table(self.zbl_table))


def _cpu64(module):
    # Copy only the trained radial/chemistry maps. Supplying CPU storage to
    # deepcopy also avoids a transient second CUDA model during preparation.
    memo = {id(t): t.detach().to(device='cpu', dtype=torch.float64 if t.is_floating_point() else t.dtype, copy=True)
            for t in (*module.parameters(), *module.buffers())}
    return deepcopy(module, memo).eval()


def _compile_block(rbf, block, condition, cutoff, lower, intervals, switch):
    fc1, fc2 = _cpu64(block.radial_fc1), _cpu64(block.radial_fc2)
    width = fc2.out_features
    coeff = torch.empty((len(condition), intervals, 6, width), dtype=torch.float64)
    for pair, features in enumerate(condition):
        def radial(r):
            inputs = torch.cat((rbf(r), features.expand(len(r), -1)), dim=1)
            return fc2(F.silu(fc1(inputs)))

        coeff[pair] = QuinticTable.compile(radial, cutoff, intervals, lower).coefficients
    return SpeciesQuinticBank(coeff, cutoff, lower, intervals, width, len(condition), switch=switch)


def _zbl_table(zbl, species):
    zbl = _cpu64(zbl)
    left = species.repeat_interleave(len(species))
    right = species.repeat(len(species))
    zi, zj = zbl.z_float[left], zbl.z_float[right]
    inverse_length = (zi.pow(.23) + zj.pow(.23)) / (.8854 * .529177210903)
    amplitude = (.5 * COULOMB_EV_A * zi * zj)[:, None] * zbl.zbl_c
    decay = inverse_length[:, None] * zbl.zbl_d
    cutoff = (zbl.outer_cov_scale * (zbl.rcov[left] + zbl.rcov[right])).clamp_max(zbl.max_cutoff)

    def screened_core(r):
        exp = torch.exp(-r[:, None, None] * decay)
        return (amplitude * exp).sum(-1) / r[:, None]

    table = QuinticTable.compile(screened_core, float(cutoff.max()), intervals=4096, lower=.05)
    # The kernel uses the analytic core below .05 Å and exactly switches
    # each species pair at its own physical cutoff over the entire domain.
    table.inner_zbl = torch.cat((amplitude, decay, cutoff[:, None], (zbl.switch_fraction * cutoff)[:, None]), 1)
    table.factored_zbl = True
    return table


@torch.no_grad()
def compile_fast_tables(model: FastPotential, atomic_numbers) -> FastTableBundle:
    """Compile unwindowed block filters and both directed pair terms, preserving model state."""
    if not isinstance(model, FastPotential) or not model.radial_species_symmetric:
        raise TypeError("Fast tables require the trained symmetric fast-family equation")
    numbers = torch.as_tensor(atomic_numbers, device='cpu')
    if numbers.ndim != 1 or not len(numbers) or numbers.dtype not in (torch.uint8, torch.int8, torch.int16, torch.int32, torch.int64):
        raise ValueError("A nonempty vector of integer atomic numbers is required")
    if numbers.min() < 1 or numbers.max() > model.max_z:
        raise ValueError(f"Atomic numbers must lie in 1..{model.max_z}")
    species, inverse = torch.unique(numbers.long(), sorted=True, return_inverse=True)
    ns = len(species)
    i, j = torch.triu_indices(ns, ns)
    lookup = torch.empty((ns, ns), dtype=torch.int32)
    lookup[i, j] = lookup[j, i] = torch.arange(len(i), dtype=torch.int32)

    rbf = _cpu64(model.rbf)
    lower = rbf.r_in
    chem = _cpu64(model.chem_embedding)(species)
    projected = _cpu64(model.radial_src)(chem)
    conditions = projected[i] + projected[j]
    banks = []
    for block, density, alignment, width in zip(model.blocks, (640, 640, 640, 320),
                                               (64, 64, 64, 32), (24, 56, 24, 4), strict=True):
        if block.radial_fc2.out_features != width:
            raise ValueError("Fast radial output widths must be (24, 56, 24, 4)")
        intervals = alignment * math.ceil((block.cutoff - lower) * density / alignment)
        banks.append(_compile_block(rbf, block, conditions, block.cutoff, lower, intervals, model.switch))

    u, v = _cpu64(model.pair_proj)(chem).chunk(2, -1)
    pair_weights = (.25 * (u[:, None] * v[None, :] + v[:, None] * u[None, :])).flatten(0, 1)

    def chemical_pair(r):
        return (rbf(r) @ pair_weights.T) * model.cutoff_envelope(r, model.pair_cutoff, model.pair_switch)[:, None]

    pair = QuinticTable.compile(chemical_pair, model.pair_cutoff, intervals=1920, lower=lower)
    zbl = _zbl_table(model.zbl, species)
    radius = max(pair.cutoff, zbl.cutoff)
    radii = tuple(sorted(set((*model.layer_cutoffs[:3], radius))))
    elements = sum(b.coefficients.numel() for b in banks)
    elements += pair.coefficients.numel() + zbl.coefficients.numel() + zbl.inner_zbl.numel()
    bytes_per_pair = math.ceil(4 * elements / len(i))
    if bytes_per_pair > 6 * 1024**2:
        raise ValueError(f"Fast coefficient storage exceeds 6 MiB per unordered pair ({bytes_per_pair} bytes)")
    return FastTableBundle(species, inverse.int(), lookup, tuple(banks), pair, zbl, radius, radii, bytes_per_pair)
