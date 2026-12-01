"""Guarded v4 normalization for the module-level training equation."""
from __future__ import annotations

import types
from collections import defaultdict

import torch
from torch import nn

THRESHOLD = 1.0e4
_STATS: dict = defaultdict(lambda: dict(calls=0, fallbacks=0, max_abs_fallback=0.0))


def dispatch_stats(reset: bool = False) -> dict:
    out = {k: dict(v) for k, v in _STATS.items()}
    if reset:
        _STATS.clear()
    return out


def _amax(x: torch.Tensor) -> float:
    """Detached global max |x| as a Python float (NaN for NaN input, 0 for empty). One device sync."""
    if x.numel() == 0:
        return 0.0
    return float(x.detach().abs().amax())


def _note_fallback(st: dict, v: float) -> None:
    st['fallbacks'] += 1
    if v == v and v > st['max_abs_fallback']:            # NaN-safe running max of the input magnitude on fallbacks
        st['max_abs_fallback'] = v


def _rsqrt_eps(v: torch.Tensor, eps: float, m: torch.Tensor) -> torch.Tensor:
    """rsqrt(v + eps / m^2) per row, formed in FP64 (eps / m^2 never underflows; m >= 1 so it never overflows)."""
    md = m.to(torch.float64)
    return torch.rsqrt(v.to(torch.float64) + eps / (md * md)).to(v.dtype)


def safe_eq_rmsnorm(x: torch.Tensor, gain: torch.Tensor, lmax: int, eps: float) -> torch.Tensor:
    """Exact overflow-proof EqRMSNorm on [N, (lmax+1)^2, C] -> same layout."""
    c = x.shape[-1]
    out = []
    for l in range(int(lmax) + 1):
        xl = x[:, l * l:(l + 1) ** 2]
        m = xl.detach().abs().amax(dim=(1, 2), keepdim=True).clamp_min(1.0)   # m = 1 (no rescale) when |x| <= 1
        y = xl / m
        ms = y.square().mean(dim=(1, 2), keepdim=True)
        out.append(y * _rsqrt_eps(ms, float(eps), m) * gain[l * c:(l + 1) * c])
    return torch.cat(out, dim=1)


def _safe_eq_rmsnorm_forward(self, x: torch.Tensor) -> torch.Tensor:
    return safe_eq_rmsnorm(x, self.gain, self.lmax, self.eps)


def _safe_layer_norm_forward(self, x: torch.Tensor) -> torch.Tensor:
    dims = tuple(range(-len(self.normalized_shape), 0))
    xd = x.to(torch.float64)
    mu = xd.mean(dim=dims, keepdim=True)
    xc = xd - mu
    var = xc.square().mean(dim=dims, keepdim=True)
    out = (xc * torch.rsqrt(var + self.eps)).to(x.dtype)
    if self.weight is not None:
        out = out * self.weight
    if self.bias is not None:
        out = out + self.bias
    return out


def _guard_module(mod: nn.Module, safe_fn, site: str, threshold: float) -> None:
    if getattr(mod, '_r164_safe_site', None):
        return
    orig = mod.forward                                  # bound method currently in effect (stock or kernel patch)

    def forward(self, x):
        st = _STATS[site]
        st['calls'] += 1
        v = _amax(x)
        if v < threshold:
            return orig(x)
        _note_fallback(st, v)
        return safe_fn(self, x)

    mod.forward = types.MethodType(forward, mod)
    mod._r164_safe_site = site


def install_safe_norms(model: nn.Module, threshold: float = THRESHOLD, mode: str = 'guarded') -> dict:
    """Install Option C on this model (module forwards).

    mode='guarded' (default, training): frozen implementation below `threshold`, exact safe composite above.
    mode='always': always the safe composite (CPU verification of the composite math only).
    """
    from hyff.models.c160_unified import EqRMSNorm
    thr = float('inf') if mode == 'always' else float(threshold)
    if mode not in ('guarded', 'always'):
        raise ValueError(mode)
    n_rms = n_ln = 0
    for mod in model.modules():
        if isinstance(mod, EqRMSNorm):
            if mode == 'always':
                mod.forward = types.MethodType(_safe_eq_rmsnorm_forward, mod)
            else:
                _guard_module(mod, _safe_eq_rmsnorm_forward, 'module.EqRMSNorm', thr)
            n_rms += 1
        elif isinstance(mod, nn.LayerNorm):
            if mode == 'always':
                mod.forward = types.MethodType(_safe_layer_norm_forward, mod)
            else:
                _guard_module(mod, _safe_layer_norm_forward, 'module.LayerNorm', thr)
            n_ln += 1
    model._safe_norms = dict(version='v4-guarded' if mode == 'guarded' else 'v4-always', threshold=thr,
                             eq_rmsnorm_modules=n_rms, layer_norm_modules=n_ln, kn_function_sites=[])
    return model._safe_norms


def install_safe_norms_pft(model: nn.Module) -> dict:
    """Install FP64 composite LayerNorm and rescaled EqRMSNorm for third derivatives."""
    from .base_model import forward_fp64
    from .c160_unified import EqRMSNorm

    if getattr(model, '_v21i_state', None) is not None:
        raise ValueError('PFT requires an unpatched training model')
    targets = []
    for name, module in model.named_modules():
        if isinstance(module, EqRMSNorm):
            fn = _safe_eq_rmsnorm_forward
        elif isinstance(module, nn.LayerNorm):
            fn = forward_fp64
        else:
            continue
        previous = vars(module).get('forward')
        if previous is not None and getattr(previous, '__func__', None) is not fn:
            raise ValueError(f'PFT norm already has a different forward at {name}')
        targets.append((module, fn))
    for module, fn in targets:
        module.forward = types.MethodType(fn, module)
    model._safe_norms = dict(version='pft-v1', modules=len(targets))
    return model._safe_norms
