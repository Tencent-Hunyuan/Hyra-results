"""Fixed-system CUDA force and molecular dynamics engine for the HyFF v1.5 Flash family."""
import math

import numpy as np
import torch

from hyff.engines.reference import system_batch
from hyff.md.device.verlet import FixedCellEngine, matmul_policy
from .model import FastPotential
from .neighbors import FastMatrixUpdater
from .node_kernels import FrozenElementSwiGLU, FrozenHead, LeanJoinedHead, local_features, node_tail, spatial_projection
from .pairs import total_pair_energy
from .tables import compile_fast_tables
from .thin_shell import thin_messages_cell
from .transport import rich_messages, scalar_terminal_messages


def _extract_system(atoms=None, *, positions=None, numbers=None, cell=None, charge=0.0, multiplicity=1):
    if atoms is not None:
        from hyff._ase import system_state
        q, mult, periodic = system_state(atoms)
        cell_host = atoms.cell.array.copy() if periodic else None
        return atoms.copy(), atoms.positions, atoms.numbers, cell_host, q, mult
    pos = np.asarray(positions, dtype=np.float64)
    z = np.asarray(numbers, dtype=np.int64)
    cell_host = None if cell is None else np.asarray(cell, dtype=np.float64).reshape(3, 3).copy()
    return None, pos, z, cell_host, float(charge), int(multiplicity)


class FastEngine(FixedCellEngine):
    matmul_precision = "highest"
    precision = "TF32x3 node maps, FP32 accumulation, FP64 final readout statistics and energy sum"

    @matmul_policy(matmul_precision)
    def __init__(self, model, atoms=None, energy_reference=None, *, weights_sha256=None,
                 positions=None, numbers=None, cell=None, charge=0.0, multiplicity=1,
                 skin=1.5, precision="tf32x3"):
        if not isinstance(model, FastPotential):
            raise TypeError("FastEngine requires a FastPotential")
        self.device = next(model.parameters()).device
        if self.device.type != "cuda" or next(model.parameters()).dtype != torch.float32:
            raise ValueError("The fast CUDA kernels require CUDA FP32 weights")
        if any(p.requires_grad for p in model.parameters()):
            raise ValueError("Freeze the model before preparing inference kernels")
        if tuple(model.block_kinds) != ("rich", "rich", "scalar_terminal", "thin0") or model.physical_lr is not None:
            raise ValueError("Unsupported fast-family interaction layout")
        self.atoms, pos_host, z_host, self.cell_host, q_val, mult_val = _extract_system(
            atoms, positions=positions, numbers=numbers, cell=cell, charge=charge, multiplicity=multiplicity)
        self.n_atoms = len(z_host)
        self.closed = False
        self.weights_sha256 = weights_sha256
        self.volume = abs(float(np.linalg.det(self.cell_host))) if self.cell_host is not None else None
        batch = system_batch(pos_host, z_host, self.cell_host, q_val, mult_val, self.device)
        self.cell = batch["cell"][0] if self.cell_host is not None else None
        self.model = model
        self._node_precision = "fp32" if precision in ("fp32", "strict") else "tf32x3"
        bundle = compile_fast_tables(model, z_host).to(self.device)
        self.table_bytes_per_pair = bundle.fp32_bytes_per_pair
        self.tables = bundle.block_banks
        self.zbl = bundle.zbl_table
        self.pair = bundle.pair_table
        self.pair_radius = bundle.pair_radius
        self.species = bundle.species_index
        self.lookup = bundle.pair_lookup
        self.neighbors = FastMatrixUpdater(model, batch, skin=skin)
        self.cell = self.neighbors.cell if self.cell_host is not None else None
        self.neutral = q_val == 0 and mult_val == 1
        self.ids = batch["batch"]
        self.totals = torch.tensor([[q_val, mult_val - 1]], device=self.device, dtype=torch.float32)
        n = self.n_atoms
        self.state = torch.tensor([q_val, mult_val - 1, math.log1p(n)], device=self.device, dtype=torch.float32).expand(n, -1)
        z = batch["atomic_numbers"]
        self.chem = model.chem_embedding(z)
        self.zero = self.chem.new_zeros(n, 2)
        self.condition = torch.cat((self.chem, self.zero), -1) if self.neutral else None
        self.initial = model.init_scalar(self.chem) + model.initial_state(self.totals[:, 0], self.totals[:, 1],
                                                                         self.totals.new_tensor([n]))
        c = model.tensor_hidden
        self.vector = self.initial.new_zeros(n, 3, c)
        self.tensor = self.initial.new_zeros(n, 5, c)
        eref = energy_reference if energy_reference is not None else getattr(model, "energy_reference", None)
        if eref is not None:
            e0 = torch.as_tensor(eref, device=self.device, dtype=torch.float64)[z]
        else:
            e0 = torch.zeros(n, device=self.device, dtype=torch.float64)
        self.offset = (e0 + model.element_offset(z).squeeze(-1).double()).sum()
        self.experts = [FrozenElementSwiGLU(b.update_mlp, z, self.condition) for b in model.blocks[:3]]
        first = model.blocks[0]
        normalized = first.scalar_norm(self.initial)
        self.first = first.sender_proj(normalized).contiguous(), (1. + first.receiver_proj(normalized)).contiguous()
        self.heads = [LeanJoinedHead(b.scalar_norm, b.sender_proj, b.receiver_proj, precision=self._node_precision)
                      for b in model.blocks[1:3]]
        shell = model.blocks[3]
        self._shell_cutoff = float(shell.cutoff)
        self._shell_width = float(shell.switch_width)
        if not (math.isfinite(self._shell_cutoff) and self._shell_cutoff > 0 and
                math.isfinite(self._shell_width) and self._shell_width > 0):
            raise ValueError("Thin shell cutoff and switch_width must be finite and positive")
        self.shell_head = FrozenHead(shell.norm, shell.sender[0], shell.sender[2], n,
            auxiliary=(shell.receiver.weight, shell.receiver.weight.new_ones(shell.channels)))
        readout = model.readouts["3"]
        self.readout = FrozenHead(model.readout_norms["3"], readout[0], readout[2], n,
                                  chem=self.chem, dynamic=not self.neutral, statistics="fp64")
        self.rich_nodes = [self._rich_node(i) for i in range(2)]
        self.forward = torch.compile(self._fixed_energy, fullgraph=True, dynamic=False,
                                     options={"triton.cudagraphs": False})

    def _electronic(self, block, scalar):
        if self.neutral:
            return scalar, self.zero
        return block.elec_attn(scalar, self.chem, self.ids, self.totals, self.state, 1)

    def _rich_node(self, index):
        block, expert = self.model.blocks[index], self.experts[index]
        def update(scalar, vector, tensor, a, v, t, degree, receiver):
            a, v, t = block._scale_aggregates(a, v, t, degree)
            gs, gv, gt = receiver.chunk(3, -1)
            scalar = scalar + block.edge_scalar_out(a * gs)
            scalar, alloc = self._electronic(block, scalar)
            vector = vector + block.edge_vector_out(v * gv[:, None])
            tensor = tensor + block.edge_tensor_out(t * gt[:, None])
            vpair, tpair = spatial_projection(vector, tensor, None, None, block.vector_uv.weight,
                                               block.tensor_uv.weight, precision=self._node_precision)
            vu, vv = vpair.chunk(2, -1)
            tu, tv = tpair.chunk(2, -1)
            features, dots = local_features(scalar, vu, vv, tu, tv, degree, block.update_norm, smooth=True,
                                           statistics="fp32", typical_degree=block.typical_degree)
            updated = expert(features, self.condition if self.neutral else torch.cat((self.chem, alloc), -1))
            scalar, vector, tensor, _ = node_tail(scalar, updated, dots, vector, tensor, vu, vv, tu, block,
                                                   self.readout, alloc, readout_enabled=False)
            return scalar, vector, tensor
        return update

    def _terminal_node(self, scalar, a, degree, receiver):
        block = self.model.blocks[2]
        log_ratio = torch.log((1. + block.typical_degree) / (1. + degree))
        a = a * torch.exp(log_ratio[:, None] * torch.sigmoid(block.deg_logit))
        scalar = scalar + block.edge_scalar_out(a * receiver)
        scalar, alloc = self._electronic(block, scalar)
        coord = torch.stack((torch.log1p(degree/block.typical_degree), degree/(degree+block.typical_degree)), -1)
        hidden = torch.cat((block.update_norm(scalar), coord), -1)
        return scalar + self.experts[2](hidden, self.condition if self.neutral else torch.cat((self.chem, alloc), -1)), alloc

    def _fixed_energy(self, positions, cell):
        cell = self.neighbors.cell if cell is None else cell
        scalar, vector, tensor = self.initial, self.vector, self.tensor
        for i, block in enumerate(self.model.blocks[:2]):
            sender, receiver = self.first if i == 0 else self.heads[i-1](scalar)
            agg = rich_messages(positions, cell, self.neighbors.local[i], sender.contiguous(), vector, tensor,
                                self.tables[i], block.switch_width, i == 0, self.species, self.lookup)
            scalar, vector, tensor = self.rich_nodes[i](scalar, vector, tensor, *agg, receiver)
        block = self.model.blocks[2]
        sender, receiver = self.heads[1](scalar)
        a, degree = scalar_terminal_messages(positions, cell, self.neighbors.local[2], sender.contiguous(),
            vector.contiguous(), tensor.contiguous(), self.tables[2], block.switch_width, self.species, self.lookup)
        scalar, alloc = self._terminal_node(scalar, a, degree, receiver)
        shell = self.model.blocks[3]
        sender, receiver = self.shell_head(scalar, self.zero)
        a = thin_messages_cell(positions, cell, self.neighbors.outer, sender.contiguous(), self.tables[3],
                               self._shell_cutoff, self._shell_width, species=self.species, pair_lookup=self.lookup)
        scalar = scalar + shell.out(a * math.sqrt(1/(1+shell.typical_degree)) * receiver)
        e = self.readout(scalar, alloc)[0].double().sum()
        pair = total_pair_energy(positions, cell, self.neighbors.view(self.pair_radius), self.species,
                                 self.zbl, self.pair, self.lookup.shape[0])
        return self.offset + e + pair

    def _energy(self, positions, cell):
        return self.forward(positions, cell)

    def set_cell(self, cell):
        """Update the periodic cell in place without recompiling or recapturing CUDA graphs."""
        if self.closed:
            raise RuntimeError("The fixed-cell engine is closed")
        if self.cell is None:
            raise ValueError("Cannot update cell on a non-periodic engine")
        cell_np = np.asarray(cell, dtype=np.float64).reshape(3, 3)
        self.neighbors.set_cell(cell_np)
        self.cell = self.neighbors.cell
        self.cell_host = cell_np.copy()
        self.volume = abs(float(np.linalg.det(cell_np)))

    def set_cell_gpu(self, cell_tensor):
        """Zero-sync GPU cell update for TorchSim NPT and variable-cell relaxation."""
        if self.closed:
            raise RuntimeError("The fixed-cell engine is closed")
        if self.cell is None:
            raise ValueError("Cannot update cell on a non-periodic engine")
        self.neighbors.set_cell_gpu(cell_tensor)
        self.cell = self.neighbors.cell
        self.cell_host = None

    def close(self):
        if not self.closed:
            self._reset_single_graphs()
            self.rich_nodes.clear()
            self.forward = self.neighbors = self.model = None
            self.tables = self.zbl = self.pair = None
            self.closed = True


def open_fast_engine(model, atoms, energy_reference, *, weights_sha256=None):
    return FastEngine(model, atoms, energy_reference, weights_sha256=weights_sha256)
