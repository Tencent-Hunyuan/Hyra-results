"""Zero-dependency native LoRA adapters and lossless checkpoint merging for HyFF.

Adapts linear layers across all HyFF architectures while preserving exact O(3)/SE(3)
equivariance and conservative autograd forces/stress:
- ``nn.Linear`` (Gen-1 presto..largo, v1.5 Flash and Pro shared linear layers)
- ``ElementSwiGLU`` / ``RankedElementSwiGLU`` (v1.5 Flash per-element SwiGLU banks)
- ``EqLinear`` and ``SO2Linear`` (v1.5 Pro equivariant channel and SO(2) edge maps)

Adapters are stored as lightweight standalone directories containing
``adapter.safetensors`` and ``adapter.json`` (format ``hyff-lora-v1``), plus an
optional per-element energy-offset delta when element energies were refitted.
``merge_lora`` folds an adapter losslessly back into a standard HyFF checkpoint
(``weights.safetensors`` + ``weights.json``) for production MD and fast engines.
"""
from __future__ import annotations

import json
import math
import os
from fnmatch import fnmatch
from pathlib import Path

import torch
import torch.nn.functional as F
from torch import nn

ADAPTER_FORMAT = 'hyff-lora-v1'
ADAPTER_WEIGHTS = 'adapter.safetensors'
ADAPTER_CONFIG = 'adapter.json'
ELEMENT_OFFSET_DELTA_KEY = '__element_offset_delta__'
DEFAULT_EXCLUDED = ('latent_charge_energy.*',)


def _init_lora_a(tensor: torch.Tensor, fan_in: int, generator: torch.Generator | None = None) -> None:
    bound = 1.0 / math.sqrt(max(int(fan_in), 1))
    if generator is None:
        nn.init.uniform_(tensor, -bound, bound)
    else:
        values = torch.empty(tensor.shape, dtype=tensor.dtype).uniform_(-bound, bound, generator=generator)
        with torch.no_grad():
            tensor.copy_(values.to(device=tensor.device))


def _matches_module(mod_name: str, pattern: str) -> bool:
    """Match a module path against a shell-style pattern (accepting ``foo`` or ``foo.*``)."""
    return fnmatch(mod_name, pattern) or fnmatch(f'{mod_name}.weight', pattern)


def _set_submodule(root: nn.Module, path: str, new_module: nn.Module) -> None:
    parts = path.split('.')
    parent = root.get_submodule('.'.join(parts[:-1])) if len(parts) > 1 else root
    setattr(parent, parts[-1], new_module)


def _equivariant_channel_dropout(x: torch.Tensor, p: float, training: bool) -> torch.Tensor:
    """Channel-wise dropout broadcast across angular rows ``[B, K, C]`` (preserves exact O(3) equivariance)."""
    if not training or p <= 0.0:
        return x
    keep = 1.0 - p
    mask = torch.empty((x.shape[0], 1, x.shape[2]), dtype=x.dtype, device=x.device).bernoulli_(keep)
    return x * (mask / keep)


# ----------------------------------------------------------------------------- LoRA wrappers

class _LoRAModule(nn.Module):
    """Base class for HyFF LoRA wrappers."""

    kind: str = ''

    def adapter_parameters(self, prefix: str) -> dict[str, nn.Parameter]:
        raise NotImplementedError

    def merge(self) -> nn.Module:
        raise NotImplementedError


class LoRALinear(_LoRAModule):
    """Low-rank adapter wrapping ``nn.Linear``: ``W_eff = W + (alpha / rank) * (B @ A)``."""

    kind = 'linear'

    def __init__(self, base: nn.Linear, rank: int, alpha: float, dropout: float = 0.0, generator=None):
        super().__init__()
        self.base = base
        self.in_features = int(base.in_features)
        self.out_features = int(base.out_features)
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.scaling = self.alpha / self.rank
        self.dropout_p = float(dropout)

        dev, dt = base.weight.device, base.weight.dtype
        self.lora_A = nn.Parameter(torch.empty((self.rank, self.in_features), device=dev, dtype=dt))
        self.lora_B = nn.Parameter(torch.zeros((self.out_features, self.rank), device=dev, dtype=dt))
        _init_lora_a(self.lora_A, self.in_features, generator)

    @property
    def weight(self) -> nn.Parameter:
        return self.base.weight

    @property
    def bias(self) -> nn.Parameter | None:
        return self.base.bias

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        out = F.linear(x, self.base.weight, self.base.bias)
        xd = F.dropout(x, p=self.dropout_p, training=self.training) if self.dropout_p > 0.0 else x
        delta = F.linear(F.linear(xd, self.lora_A), self.lora_B) * self.scaling
        return out + delta

    def adapter_parameters(self, prefix: str) -> dict[str, nn.Parameter]:
        return {f'{prefix}.lora_A': self.lora_A, f'{prefix}.lora_B': self.lora_B}

    def merge(self) -> nn.Linear:
        with torch.no_grad():
            delta = (self.lora_B.detach().double() @ self.lora_A.detach().double()) * self.scaling
            merged = (self.base.weight.detach().double() + delta).to(self.base.weight.dtype)
            self.base.weight.copy_(merged)
        return self.base


class LoRAElementSwiGLU(_LoRAModule):
    """Per-element low-rank adapter wrapping ``ElementSwiGLU`` / ``RankedElementSwiGLU``."""

    kind = 'element_swiglu'
    _BANKS = (
        ('in', 'w_in'),
        ('gate_up', 'w_gate_up'),
        ('down', 'w_down'),
        ('out', 'w_out'),
    )

    def __init__(self, base: nn.Module, rank: int, alpha: float, dropout: float = 0.0, generator=None):
        super().__init__()
        self.base = base
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.scaling = self.alpha / self.rank
        self.dropout_p = float(dropout)

        for tag, attr in self._BANKS:
            w = getattr(base, attr)
            n_elem, rows, cols = w.shape
            a = nn.Parameter(torch.empty((n_elem, self.rank, cols), device=w.device, dtype=w.dtype))
            b = nn.Parameter(torch.zeros((n_elem, rows, self.rank), device=w.device, dtype=w.dtype))
            _init_lora_a(a, cols, generator)
            setattr(self, f'lora_A_{tag}', a)
            setattr(self, f'lora_B_{tag}', b)

        cw = base.condition.weight
        c_rows, c_cols = cw.shape
        self.lora_A_cond = nn.Parameter(torch.empty((self.rank, c_cols), device=cw.device, dtype=cw.dtype))
        self.lora_B_cond = nn.Parameter(torch.zeros((c_rows, self.rank), device=cw.device, dtype=cw.dtype))
        _init_lora_a(self.lora_A_cond, c_cols, generator)

    def forward(self, x: torch.Tensor, cond: torch.Tensor, groups):
        species, sizes, order, inverse = groups
        base = self.base
        scale = self.scaling
        use_drop = self.dropout_p > 0.0 and self.training

        if use_drop:
            cd = F.dropout(cond, p=self.dropout_p, training=True)
            shift_all = F.linear(cond, base.condition.weight, base.condition.bias) + (
                F.linear(F.linear(cd, self.lora_A_cond), self.lora_B_cond) * scale
            )
            shifts = shift_all[order].split(sizes)
            features = x[order].split(sizes)
            w_in_s = base.w_in.index_select(0, species).unbind()
            w_gu_s = base.w_gate_up.index_select(0, species).unbind()
            w_dn_s = base.w_down.index_select(0, species).unbind()
            w_ot_s = base.w_out.index_select(0, species).unbind()
            bias_s = base.bias.index_select(0, species).unbind()
            a_in_s, b_in_s = self.lora_A_in.index_select(0, species).unbind(), self.lora_B_in.index_select(0, species).unbind()
            a_gu_s, b_gu_s = self.lora_A_gate_up.index_select(0, species).unbind(), self.lora_B_gate_up.index_select(0, species).unbind()
            a_dn_s, b_dn_s = self.lora_A_down.index_select(0, species).unbind(), self.lora_B_down.index_select(0, species).unbind()
            a_ot_s, b_ot_s = self.lora_A_out.index_select(0, species).unbind(), self.lora_B_out.index_select(0, species).unbind()

            def _lin(v, w, a, b, bias=None):
                vd = F.dropout(v, p=self.dropout_p, training=True)
                return F.linear(v, w, bias) + F.linear(F.linear(vd, a), b) * scale

            outputs = []
            for vals, sh, wi, ai, bi, wg, ag, bg, wd, ad, bd, wo, ao, bo, bs in zip(
                features, shifts,
                w_in_s, a_in_s, b_in_s,
                w_gu_s, a_gu_s, b_gu_s,
                w_dn_s, a_dn_s, b_dn_s,
                w_ot_s, a_ot_s, b_ot_s,
                bias_s,
            ):
                latent = _lin(vals, wi, ai, bi) + sh
                g, u = _lin(latent, wg, ag, bg, bs).chunk(2, -1)
                mid = _lin(F.silu(g) * u, wd, ad, bd)
                outputs.append(_lin(mid, wo, ao, bo))
            return torch.cat(outputs)[inverse] * base.out_gate

        cw_eff = base.condition.weight + scale * (self.lora_B_cond @ self.lora_A_cond)
        shifts = F.linear(cond, cw_eff, base.condition.bias)[order].split(sizes)
        features = x[order].split(sizes)
        eff_banks = []
        for tag, attr in self._BANKS:
            w = getattr(base, attr).index_select(0, species)
            a = getattr(self, f'lora_A_{tag}').index_select(0, species)
            b = getattr(self, f'lora_B_{tag}').index_select(0, species)
            eff_banks.append((w + scale * torch.bmm(b, a)).unbind())
        eff_banks.append(base.bias.index_select(0, species).unbind())
        outputs = []
        for values, shift, w_in, gate_up, down, w_out, bias in zip(features, shifts, *eff_banks):
            latent = F.linear(values, w_in) + shift
            g, u = F.linear(latent, gate_up, bias).chunk(2, -1)
            outputs.append(F.linear(F.linear(F.silu(g) * u, down), w_out))
        return torch.cat(outputs)[inverse] * base.out_gate

    def adapter_parameters(self, prefix: str) -> dict[str, nn.Parameter]:
        out = {}
        for tag, _ in self._BANKS:
            out[f'{prefix}.lora_A_{tag}'] = getattr(self, f'lora_A_{tag}')
            out[f'{prefix}.lora_B_{tag}'] = getattr(self, f'lora_B_{tag}')
        out[f'{prefix}.lora_A_cond'] = self.lora_A_cond
        out[f'{prefix}.lora_B_cond'] = self.lora_B_cond
        return out

    def merge(self) -> nn.Module:
        with torch.no_grad():
            for tag, attr in self._BANKS:
                w = getattr(self.base, attr)
                a = getattr(self, f'lora_A_{tag}')
                b = getattr(self, f'lora_B_{tag}')
                delta = torch.bmm(b.detach().double(), a.detach().double()) * self.scaling
                w.copy_((w.detach().double() + delta).to(w.dtype))
            cw = self.base.condition.weight
            c_delta = (self.lora_B_cond.detach().double() @ self.lora_A_cond.detach().double()) * self.scaling
            cw.copy_((cw.detach().double() + c_delta).to(cw.dtype))
        return self.base


class LoRAEqLinear(_LoRAModule):
    """Per-order O(3)-equivariant low-rank adapter wrapping ``EqLinear``."""

    kind = 'eq_linear'

    def __init__(self, base: nn.Module, rank: int, alpha: float, dropout: float = 0.0, generator=None):
        super().__init__()
        self.base = base
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.scaling = self.alpha / self.rank
        self.dropout_p = float(dropout)

        w = base.weight
        n_orders, c_in, c_out = w.shape
        self.lora_A = nn.Parameter(torch.empty((n_orders, c_in, self.rank), device=w.device, dtype=w.dtype))
        self.lora_B = nn.Parameter(torch.zeros((n_orders, self.rank, c_out), device=w.device, dtype=w.dtype))
        _init_lora_a(self.lora_A, c_in, generator)

    @property
    def weight(self) -> nn.Parameter:
        return self.base.weight

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        lmax = self.base.lmax
        if self.dropout_p > 0.0 and self.training:
            xd = _equivariant_channel_dropout(x, self.dropout_p, True)
            parts = []
            for l in range(lmax + 1):
                sl = slice(l * l, (l + 1) ** 2)
                base_y = x[:, sl] @ self.base.weight[l]
                delta_y = (xd[:, sl] @ self.lora_A[l]) @ self.lora_B[l] * self.scaling
                parts.append(base_y + delta_y)
            return torch.cat(parts, dim=1)
        w_eff = self.base.weight + self.scaling * torch.bmm(self.lora_A, self.lora_B)
        return torch.cat([x[:, l * l:(l + 1) ** 2] @ w_eff[l] for l in range(lmax + 1)], dim=1)

    def adapter_parameters(self, prefix: str) -> dict[str, nn.Parameter]:
        return {f'{prefix}.lora_A': self.lora_A, f'{prefix}.lora_B': self.lora_B}

    def merge(self) -> nn.Module:
        with torch.no_grad():
            delta = torch.bmm(self.lora_A.detach().double(), self.lora_B.detach().double()) * self.scaling
            merged = (self.base.weight.detach().double() + delta).to(self.base.weight.dtype)
            self.base.weight.copy_(merged)
        return self.base


class LoRASO2Linear(_LoRAModule):
    """SO(2)-equivariant low-rank adapter wrapping ``SO2Linear`` (m=0 and m>0 blocks)."""

    kind = 'so2_linear'

    def __init__(self, base: nn.Module, rank: int, alpha: float, dropout: float = 0.0, generator=None):
        super().__init__()
        self.base = base
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.scaling = self.alpha / self.rank
        self.dropout_p = float(dropout)

        w0 = base.w0
        self.lora_A_0 = nn.Parameter(torch.empty((w0.shape[0], self.rank), device=w0.device, dtype=w0.dtype))
        self.lora_B_0 = nn.Parameter(torch.zeros((self.rank, w0.shape[1]), device=w0.device, dtype=w0.dtype))
        _init_lora_a(self.lora_A_0, w0.shape[0], generator)

        self.lora_A_m = nn.ParameterList()
        self.lora_B_m = nn.ParameterList()
        for wm in base.wm:
            am = nn.Parameter(torch.empty((wm.shape[0], self.rank), device=wm.device, dtype=wm.dtype))
            bm = nn.Parameter(torch.zeros((self.rank, wm.shape[1]), device=wm.device, dtype=wm.dtype))
            _init_lora_a(am, wm.shape[0], generator)
            self.lora_A_m.append(am)
            self.lora_B_m.append(bm)

    def forward(self, x: torch.Tensor, rad=None, inject=None):
        base = self.base
        e = x.shape[0]
        lay = base.layout
        n0 = lay.blocks[0][2]
        n_ls = tuple(b[2] for b in lay.blocks[1:])
        sizes = [n0]
        for n_l in n_ls:
            sizes.append(n_l)
            sizes.append(n_l)

        w0_delta = self.scaling * (self.lora_A_0 @ self.lora_B_0)
        wm_deltas = [self.scaling * (a @ b) for a, b in zip(self.lora_A_m, self.lora_B_m)]
        use_drop = self.dropout_p > 0.0 and self.training

        parts = torch.split(x, sizes, dim=1)
        rads = torch.split(rad, [n0] + list(n_ls), dim=1) if rad is not None else None
        p0 = parts[0] if rads is None else parts[0] * rads[0]
        if use_drop:
            p0_d = _equivariant_channel_dropout(p0, self.dropout_p, True)
            y0 = p0.reshape(e, n0 * base.c_in) @ base.w0 + p0_d.reshape(e, n0 * base.c_in) @ w0_delta
            if inject is not None:
                inj = inject * rads[0][:, 0] if rads is not None else inject
                inj_d = F.dropout(inj, p=self.dropout_p, training=True)
                y0 = y0 + inj @ base.w0[:base.c_in] + inj_d @ w0_delta[:base.c_in]
        else:
            w0_eff = base.w0 + w0_delta
            y0 = p0.reshape(e, n0 * base.c_in) @ w0_eff
            if inject is not None:
                inj = inject * rads[0][:, 0] if rads is not None else inject
                y0 = y0 + inj @ w0_eff[:base.c_in]

        extra = None
        if base.extra:
            y0, extra = torch.split(y0, [n0 * base.c_out, base.extra], dim=-1)
        y0 = y0.reshape(e, n0, base.c_out)
        outs = [y0[:, :1] + base.b0, y0[:, 1:]]

        for k, n_l in enumerate(n_ls):
            xp, xm = parts[1 + 2 * k], parts[2 + 2 * k]
            if rads is not None:
                xp, xm = xp * rads[1 + k], xm * rads[1 + k]
            if use_drop:
                # Share one channel mask across (+m, -m) pairs to keep SO(2)/O(3) equivariance exact.
                keep = 1.0 - self.dropout_p
                mask = torch.empty((e, 1, base.c_in), dtype=xp.dtype, device=xp.device).bernoulli_(keep) / keep
                zp = xp.reshape(e, n_l * base.c_in) @ base.wm[k] + (xp * mask).reshape(e, n_l * base.c_in) @ wm_deltas[k]
                zm = xm.reshape(e, n_l * base.c_in) @ base.wm[k] + (xm * mask).reshape(e, n_l * base.c_in) @ wm_deltas[k]
            else:
                w_eff = base.wm[k] + wm_deltas[k]
                zp = xp.reshape(e, n_l * base.c_in) @ w_eff
                zm = xm.reshape(e, n_l * base.c_in) @ w_eff
            if base.chiral:
                kk = n_l * base.c_out
                zp, zm = zp[:, :kk] - zm[:, kk:], zp[:, kk:] + zm[:, :kk]
            outs.append(zp.reshape(e, n_l, base.c_out))
            outs.append(zm.reshape(e, n_l, base.c_out))
        return torch.cat(outs, dim=1), extra

    def adapter_parameters(self, prefix: str) -> dict[str, nn.Parameter]:
        out = {f'{prefix}.lora_A_0': self.lora_A_0, f'{prefix}.lora_B_0': self.lora_B_0}
        for k, (am, bm) in enumerate(zip(self.lora_A_m, self.lora_B_m)):
            out[f'{prefix}.lora_A_m{k}'] = am
            out[f'{prefix}.lora_B_m{k}'] = bm
        return out

    def merge(self) -> nn.Module:
        with torch.no_grad():
            d0 = (self.lora_A_0.detach().double() @ self.lora_B_0.detach().double()) * self.scaling
            self.base.w0.copy_((self.base.w0.detach().double() + d0).to(self.base.w0.dtype))
            for k, (am, bm) in enumerate(zip(self.lora_A_m, self.lora_B_m)):
                dk = (am.detach().double() @ bm.detach().double()) * self.scaling
                self.base.wm[k].copy_((self.base.wm[k].detach().double() + dk).to(self.base.wm[k].dtype))
        return self.base


# ----------------------------------------------------------------------------- discovery & injection

def _module_kind(mod: nn.Module) -> str | None:
    if isinstance(mod, _LoRAModule):
        return None
    if isinstance(mod, nn.Linear):
        return 'linear'
    from hyff.models.next_element import ElementSwiGLU
    if isinstance(mod, ElementSwiGLU):
        return 'element_swiglu'
    from hyff.models.flagship.model import EqLinear, SO2Linear
    if isinstance(mod, EqLinear):
        return 'eq_linear'
    if isinstance(mod, SO2Linear):
        return 'so2_linear'
    return None


def _wrap_module(mod: nn.Module, kind: str, rank: int, alpha: float, dropout: float, generator=None) -> _LoRAModule:
    if kind == 'linear':
        return LoRALinear(mod, rank, alpha, dropout, generator=generator)
    if kind == 'element_swiglu':
        return LoRAElementSwiGLU(mod, rank, alpha, dropout, generator=generator)
    if kind == 'eq_linear':
        return LoRAEqLinear(mod, rank, alpha, dropout, generator=generator)
    if kind == 'so2_linear':
        return LoRASO2Linear(mod, rank, alpha, dropout, generator=generator)
    raise ValueError(f'Unsupported LoRA module kind {kind!r}')


def _lora_param_count(mod: nn.Module, kind: str, rank: int) -> int:
    if kind == 'linear':
        return rank * (int(mod.in_features) + int(mod.out_features))
    if kind == 'element_swiglu':
        total = 0
        for _, attr in LoRAElementSwiGLU._BANKS:
            n_elem, rows, cols = getattr(mod, attr).shape
            total += n_elem * rank * (rows + cols)
        c_rows, c_cols = mod.condition.weight.shape
        return total + rank * (c_rows + c_cols)
    if kind == 'eq_linear':
        n_orders, c_in, c_out = mod.weight.shape
        return n_orders * rank * (c_in + c_out)
    if kind == 'so2_linear':
        total = rank * (mod.w0.shape[0] + mod.w0.shape[1])
        for wm in mod.wm:
            total += rank * (wm.shape[0] + wm.shape[1])
        return total
    raise ValueError(f'Unsupported LoRA module kind {kind!r}')


def eligible_lora_modules(model: nn.Module, *, excluded=DEFAULT_EXCLUDED) -> list[tuple[str, nn.Module, str]]:
    """Return ``[(module_name, module, kind)]`` eligible for LoRA adaptation (top-down, non-overlapping)."""
    found: list[tuple[str, nn.Module, str]] = []

    def walk(module: nn.Module, prefix: str) -> None:
        for child_name, child in module.named_children():
            full = f'{prefix}.{child_name}' if prefix else child_name
            if any(_matches_module(full, pat) for pat in excluded):
                continue
            kind = _module_kind(child)
            if kind is not None:
                found.append((full, child, kind))
                # Do not descend into wrapped modules (e.g. ElementSwiGLU.condition is adapted atomically).
                continue
            walk(child, full)

    walk(model, '')
    return found


def lora_target_groups(model: nn.Module, rank: int, *, targets=(), freeze=(), excluded=DEFAULT_EXCLUDED):
    """Return ``[(group, lora_params, base_params, n_modules)]`` for previewing ``--lora-targets``."""
    eligible = eligible_lora_modules(model, excluded=excluded)
    selected = _select_modules(model, eligible, targets=targets, freeze=freeze)
    groups: dict[str, list[int]] = {}
    for name, mod, kind in selected:
        parts = name.split('.')
        key = '.'.join(parts[:3]) if parts[0] == 'blocks' and len(parts) >= 3 else parts[0]
        entry = groups.setdefault(key, [0, 0, 0])
        entry[0] += _lora_param_count(mod, kind, rank)
        entry[1] += sum(p.numel() for p in mod.parameters())
        entry[2] += 1
    return [(key, vals[0], vals[1], vals[2]) for key, vals in groups.items()]


def _select_modules(
    model: nn.Module,
    eligible: list[tuple[str, nn.Module, str]],
    *,
    targets=(),
    freeze=(),
) -> list[tuple[str, nn.Module, str]]:
    eligible_names = [name for name, _, _ in eligible]
    param_names = [name for name, _ in model.named_parameters()]
    for pattern in targets:
        if not any(_matches_module(name, pattern) for name in eligible_names):
            raise ValueError(
                f'LoRA target pattern {pattern!r} matches no eligible layer '
                '(list groups with hyff finetune --lora-rank <R> --list-parameters)'
            )
    for pattern in freeze:
        if not (any(_matches_module(name, pattern) for name in eligible_names)
                or any(fnmatch(name, pattern) for name in param_names)):
            raise ValueError(
                f'Freeze pattern {pattern!r} matches no parameter '
                '(list groups with hyff finetune --list-parameters)'
            )
    selected = []
    for name, mod, kind in eligible:
        if targets and not any(_matches_module(name, pat) for pat in targets):
            continue
        if freeze and any(_matches_module(name, pat) for pat in freeze):
            continue
        selected.append((name, mod, kind))
    if not selected:
        raise ValueError('No eligible layer selected for LoRA with these lora_targets/freeze patterns')
    return selected


def apply_lora(
    model: nn.Module,
    *,
    rank: int,
    alpha: float | None = None,
    dropout: float = 0.0,
    targets=(),
    freeze=(),
    excluded=DEFAULT_EXCLUDED,
    seed: int | None = None,
) -> dict:
    """Freeze all base parameters of ``model`` and attach trainable LoRA adapters to selected layers."""
    if isinstance(rank, bool) or not isinstance(rank, int) or rank < 1:
        raise ValueError(f'lora_rank must be a positive integer, got {rank!r}')
    alpha_val = float(rank) if alpha is None else float(alpha)
    if not (math.isfinite(alpha_val) and alpha_val > 0):
        raise ValueError(f'lora_alpha must be a positive finite number, got {alpha!r}')
    if not (isinstance(dropout, (int, float)) and math.isfinite(dropout) and 0.0 <= float(dropout) < 1.0):
        raise ValueError(f'lora_dropout must be in [0, 1), got {dropout!r}')

    base_total = sum(p.numel() for p in model.parameters())
    eligible = eligible_lora_modules(model, excluded=excluded)
    selected = _select_modules(model, eligible, targets=list(targets), freeze=list(freeze))

    for param in model.parameters():
        param.requires_grad_(False)

    gen = None
    if seed is not None:
        gen = torch.Generator(device='cpu')
        gen.manual_seed(int(seed))

    adapted: dict[str, str] = {}
    trainable = 0
    for name, mod, kind in selected:
        wrapped = _wrap_module(mod, kind, rank=rank, alpha=alpha_val, dropout=float(dropout), generator=gen)
        _set_submodule(model, name, wrapped)
        adapted[name] = kind
        trainable += sum(p.numel() for p in wrapped.adapter_parameters(name).values())

    return dict(
        rank=rank,
        alpha=alpha_val,
        dropout=float(dropout),
        targets=list(targets),
        modules=adapted,
        trainable_parameters=trainable,
        base_parameters=base_total,
    )


def lora_modules(model: nn.Module) -> dict[str, _LoRAModule]:
    """Return ``{module_name: wrapper}`` for every installed LoRA wrapper on ``model``."""
    return {name: mod for name, mod in model.named_modules() if isinstance(mod, _LoRAModule)}


# ----------------------------------------------------------------------------- adapter IO & merging

def extract_adapter_state(
    model: nn.Module,
    *,
    base_element_offset: torch.Tensor | None = None,
) -> tuple[dict[str, torch.Tensor], bool]:
    """Extract CPU contiguous adapter tensors (LoRA matrices + optional element_offset delta)."""
    wrappers = lora_modules(model)
    if not wrappers:
        raise ValueError('Model has no LoRA adapters attached')
    state: dict[str, torch.Tensor] = {}
    for name, wrapper in wrappers.items():
        for key, param in wrapper.adapter_parameters(name).items():
            state[key] = param.detach().to('cpu').contiguous().clone()

    has_delta = False
    elem_mod = getattr(model, 'element_offset', None)
    if base_element_offset is not None and elem_mod is not None:
        current = elem_mod.weight.detach().to('cpu', dtype=torch.float64)
        base = base_element_offset.detach().to('cpu', dtype=torch.float64)
        delta = (current - base).to(elem_mod.weight.dtype)
        if bool((delta != 0).any()):
            state[ELEMENT_OFFSET_DELTA_KEY] = delta.contiguous()
            has_delta = True
    return state, has_delta


def load_adapter_state(
    model: nn.Module,
    state: dict[str, torch.Tensor],
    *,
    base_element_offset: torch.Tensor | None = None,
) -> None:
    """Load saved LoRA adapter tensors (and optional element_offset delta) into a LoRA-wrapped model."""
    wrappers = lora_modules(model)
    expected: dict[str, nn.Parameter] = {}
    for name, wrapper in wrappers.items():
        expected.update(wrapper.adapter_parameters(name))

    provided_lora = {k: v for k, v in state.items() if k != ELEMENT_OFFSET_DELTA_KEY}
    if set(provided_lora) != set(expected):
        missing = sorted(set(expected) - set(provided_lora))
        extra = sorted(set(provided_lora) - set(expected))
        raise ValueError(f'Adapter tensors do not match model LoRA modules (missing={missing[:3]}, extra={extra[:3]})')

    with torch.no_grad():
        for key, param in expected.items():
            tensor = provided_lora[key]
            if tensor.shape != param.shape:
                raise ValueError(f'Adapter tensor {key} has shape {tuple(tensor.shape)}, expected {tuple(param.shape)}')
            param.copy_(tensor.to(device=param.device, dtype=param.dtype))

        elem_mod = getattr(model, 'element_offset', None)
        if ELEMENT_OFFSET_DELTA_KEY in state:
            if elem_mod is None:
                raise ValueError('Adapter carries an element_offset delta, but this model has no element_offset')
            delta = state[ELEMENT_OFFSET_DELTA_KEY].to(device=elem_mod.weight.device, dtype=torch.float64)
            if delta.shape != elem_mod.weight.shape:
                raise ValueError(
                    f'Adapter element_offset delta has shape {tuple(delta.shape)}, '
                    f'expected {tuple(elem_mod.weight.shape)}'
                )
            base_w = (base_element_offset.to(device=elem_mod.weight.device, dtype=torch.float64)
                      if base_element_offset is not None else elem_mod.weight.detach().double())
            elem_mod.weight.copy_((base_w + delta).to(elem_mod.weight.dtype))
        elif base_element_offset is not None and elem_mod is not None:
            elem_mod.weight.copy_(base_element_offset.to(device=elem_mod.weight.device, dtype=elem_mod.weight.dtype))


def adapter_paths(adapter) -> tuple[Path, Path]:
    """Return ``(adapter_safetensors, adapter_json)`` for an adapter directory or .safetensors file."""
    path = Path(adapter).expanduser().absolute()
    if path.is_dir():
        weights_file = path / ADAPTER_WEIGHTS
        config_file = path / ADAPTER_CONFIG
    elif path.suffix == '.safetensors':
        weights_file = path
        config_file = path.with_suffix('.json')
    else:
        raise ValueError(f'Expected an adapter directory or {ADAPTER_WEIGHTS} file, got {adapter!r}')
    if not weights_file.is_file():
        raise FileNotFoundError(f'Missing LoRA adapter weights: {weights_file}')
    if not config_file.is_file():
        raise FileNotFoundError(f'Missing LoRA adapter metadata: {config_file}')
    return weights_file, config_file


def read_adapter_config(adapter) -> tuple[Path, dict]:
    """Read and validate ``adapter.json`` (including SHA256 verification of ``adapter.safetensors``)."""
    from hyff.weights import sha256
    weights_file, config_file = adapter_paths(adapter)
    config = json.loads(config_file.read_text())
    if not isinstance(config, dict) or config.get('format') != ADAPTER_FORMAT:
        raise ValueError(f'Unsupported LoRA adapter format in {config_file}; expected {ADAPTER_FORMAT!r}')
    for required in ('rank', 'alpha', 'modules', 'base'):
        if required not in config:
            raise ValueError(f'{config_file} is missing required field {required!r}')
    if not isinstance(config['modules'], dict) or not config['modules']:
        raise ValueError(f'{config_file}: modules must be a nonempty mapping')
    expected_sha = config.get('adapter_sha256')
    if expected_sha and sha256(weights_file) != expected_sha:
        raise ValueError(f'Adapter weights SHA256 differs from {config_file.name}')
    return weights_file, config


def read_adapter(adapter) -> tuple[Path, dict, dict[str, torch.Tensor]]:
    """Read and verify a saved HyFF LoRA adapter directory or file."""
    from safetensors.torch import load_file
    weights_file, config = read_adapter_config(adapter)
    state = load_file(str(weights_file), device='cpu')
    return weights_file, config, state


def save_adapter(
    model: nn.Module,
    directory,
    *,
    source: dict,
    rank: int,
    alpha: float,
    dropout: float = 0.0,
    targets=(),
    base_element_offset: torch.Tensor | None = None,
) -> Path:
    """Write ``adapter.safetensors`` and ``adapter.json`` to ``directory``."""
    from safetensors.torch import save_file
    from hyff.weights import config_path, entry_path, sha256

    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    wrappers = lora_modules(model)
    state, has_delta = extract_adapter_state(model, base_element_offset=base_element_offset)

    target = directory / ADAPTER_WEIGHTS
    temporary = directory / (ADAPTER_WEIGHTS + '.pending')
    save_file(state, str(temporary))
    os.replace(temporary, target)

    model_id = None
    if source.get('weights'):
        source_cfg = json.loads(config_path(entry_path(source['weights'])).read_text())
        model_id = source_cfg.get('model_id')

    meta = dict(
        format=ADAPTER_FORMAT,
        rank=int(rank),
        alpha=float(alpha),
        dropout=float(dropout),
        targets=list(targets),
        modules={name: wrapper.kind for name, wrapper in wrappers.items()},
        has_element_offset_delta=has_delta,
        base=dict(
            model=source.get('model'),
            model_id=model_id,
            weights_sha256=source.get('sha256'),
        ),
        adapter_sha256=sha256(target),
    )
    (directory / ADAPTER_CONFIG).write_text(json.dumps(meta, indent=1) + '\n')
    return directory


def merge_lora_in_place(model: nn.Module) -> int:
    """Merge every attached LoRA adapter into its base layer and unwrap back to plain modules."""
    wrappers = lora_modules(model)
    for name, wrapper in wrappers.items():
        merged = wrapper.merge()
        _set_submodule(model, name, merged)
    return len(wrappers)


def apply_adapter(
    model: nn.Module,
    adapter,
    *,
    merge: bool = False,
    base_sha256: str | None = None,
    check_base: bool = True,
) -> dict:
    """Attach a saved LoRA adapter onto a loaded base ``model`` (optionally merging in place)."""
    _, config, state = read_adapter(adapter)
    expected_base = config['base'].get('weights_sha256')
    if check_base and base_sha256 is not None and expected_base and base_sha256 != expected_base:
        raise ValueError(
            f'LoRA adapter was trained on base checkpoint sha256={expected_base[:12]}..., '
            f'but got {base_sha256[:12]}...; pass matching base weights or check_base=False'
        )

    rank = int(config['rank'])
    alpha = float(config['alpha'])
    for name, kind in config['modules'].items():
        try:
            mod = model.get_submodule(name)
        except AttributeError as exc:
            raise ValueError(f'Adapter module {name!r} not found in base model') from exc
        actual_kind = _module_kind(mod)
        if actual_kind != kind:
            raise ValueError(f'Adapter module {name!r} expects {kind!r}, but base model has {type(mod).__name__}')
        wrapped = _wrap_module(mod, kind, rank=rank, alpha=alpha, dropout=0.0)
        _set_submodule(model, name, wrapped)

    load_adapter_state(model, state)
    if merge:
        merge_lora_in_place(model)
    return config


def merge_lora(adapter, output, *, model: str | None = None, weights: str | None = None, check_base: bool = True) -> Path:
    """Merge a saved HyFF LoRA adapter into a standard standalone HyFF checkpoint.

    The merged checkpoint (``output/weights.safetensors`` + ``output/weights.json``) has the
    exact architecture and state-dict keys of the base model and works directly with
    ``hyff.load``, ``hyff.create_engine``, ``hyff.Simulation``, ``HyFFCalculator``,
    ``HyFFTorchSimModel``, and ``HyFFLAMMPSDriver``.
    """
    from hyff.finetuning import export_weights
    from hyff.registry import resolve
    from hyff.weights import load_model

    _, config = read_adapter_config(adapter)
    base_model_name = model
    if base_model_name is None and weights is None:
        base_model_name = config['base'].get('model')
        if base_model_name is None:
            raise ValueError(
                'Adapter has no named base model in adapter.json; pass weights=... (--weights) '
                'pointing to the base checkpoint used for training'
            )

    selection = resolve(base_model_name, weights, engine='reference')
    loaded, _ = load_model(selection.weights, 'cpu')
    apply_adapter(loaded, adapter, merge=True, base_sha256=selection.sha256, check_base=check_base)
    return export_weights(loaded, selection.weights, output)


__all__ = [
    'ADAPTER_CONFIG', 'ADAPTER_FORMAT', 'ADAPTER_WEIGHTS', 'ELEMENT_OFFSET_DELTA_KEY',
    'LoRAElementSwiGLU', 'LoRAEqLinear', 'LoRALinear', 'LoRASO2Linear',
    'apply_adapter', 'apply_lora', 'eligible_lora_modules', 'extract_adapter_state',
    'load_adapter_state', 'lora_modules', 'lora_target_groups', 'merge_lora',
    'merge_lora_in_place', 'read_adapter', 'read_adapter_config', 'save_adapter',
]
