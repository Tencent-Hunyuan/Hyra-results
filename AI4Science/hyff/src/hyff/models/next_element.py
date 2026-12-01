"""Element-routed, factored SwiGLU with one active expert per atom."""
from __future__ import annotations

import torch
from torch import nn
import torch.nn.functional as F

from .l2_potential import _linear


def element_groups(z):
    """One permutation per batch, shared by all blocks. Fixed MD boxes bind it once."""
    if not z.numel():
        return z.new_zeros(1), [0], z, z  # Z=0 is the empty batch's zero-row slice.
    order = torch.argsort(z, stable=True)
    species, counts = torch.unique_consecutive(z[order], return_counts=True)
    return species, counts.tolist(), order, torch.argsort(order)


class ElementSwiGLU(nn.Module):
    """Full-width gate with low-rank input/output matrices for each element."""

    def __init__(self, in_dim, ff_dim, out_dim, cond_dim, chemistry, gate_init):
        super().__init__()
        rank = max(1, ff_dim // 8)
        self.condition = _linear(cond_dim, rank, bias=False)
        with torch.no_grad():
            # The projected periodic embedding scales a common Xavier template.
            # A small independent residual breaks degeneracy even for similar elements.
            gain = 1 + .1 * F.linear(chemistry, self.condition.weight[:, :-2]).tanh()
            def bank(rows, cols, scale):
                template = nn.init.xavier_uniform_(chemistry.new_empty(rows, cols))
                weights = chemistry.new_empty(len(chemistry), rows, cols)
                weights.normal_(std=.02 * (2 / (rows + cols)) ** .5)
                return nn.Parameter(weights.add_(template * scale))
            self.w_in = bank(rank, in_dim, gain[:, :, None])
            self.w_gate_up = bank(2 * ff_dim, rank, gain[:, None, :])
            self.w_down = bank(rank, ff_dim, gain[:, :, None])
            self.w_out = bank(out_dim, rank, gain[:, None, :])
        self.bias = nn.Parameter(chemistry.new_zeros(len(chemistry), 2 * ff_dim))
        self.out_gate = nn.Parameter(chemistry.new_full((out_dim,), gate_init))

    def forward(self, x, cond, groups):
        species, sizes, order, inverse = groups
        # Select once per distinct element, never allocate one matrix per atom.
        banks = [w.index_select(0, species).unbind() for w in
                 (self.w_in, self.w_gate_up, self.w_down, self.w_out, self.bias)]
        features = x[order].split(sizes)
        shifts = self.condition(cond)[order].split(sizes)
        outputs = []
        for values, shift, w_in, gate_up, down, w_out, bias in zip(features, shifts, *banks):
            latent = F.linear(values, w_in) + shift
            g, u = F.linear(latent, gate_up, bias).chunk(2, -1)
            outputs.append(F.linear(F.linear(F.silu(g) * u, down), w_out))
        return torch.cat(outputs)[inverse] * self.out_gate
