"""Zero-regression `SiteHead-v1.5` side branch for binding-site prediction.

The released HyDeNovo-1.0 site head was trained on holo complexes only, so it predicts a binding
site for a ligand-free (apo) structure far too eagerly: on a 170-complex strict post-2024 holdout it
scores Apo Macro AUROC 0.5477 and fires on 92% of non-interacting decoys (ideally ~50%).

Retraining the head in place would move the generative trunk. Instead this module keeps the trunk
bit-exact and swaps in **only** the site-head side branch — `transformer_layers.12-13`,
`pair_update_layers.12` and `site_head`, ~28.5 M parameters / 57 MB BF16 — for the duration of a
`predict_sites` call, restoring the original tensors on exit.

Measured on 170 strict post-2024 complexes (`unf2_p050_d025_s0` arm):

    arm                  Holo Macro   Apo Macro   Decoy misfire (ideally 0.50)
    released baseline       0.9994      0.5477            0.9208
    SiteHead-v1.5           0.9974      0.8275            0.5112

with trunk feature max-abs-difference exactly ``0.0`` before vs. after a `predict_sites` call.

The checkpoint is a plain ``state_dict`` (or ``{"sidebranch_state_dict": ...}``) keyed by
``model.nn`` parameter names. Side branches are trained separately and combined with
:func:`make_weight_soup`.
"""
from __future__ import annotations

from contextlib import contextmanager
from pathlib import Path
from typing import Any, Iterator

import torch
from safetensors.torch import load_file as load_safetensors

SIDEBRANCH_PREFIXES = (
    "transformer_layers.12.",
    "transformer_layers.13.",
    "pair_update_layers.12.",
    "site_head.",
)


def _load_sidebranch_sd(ckpt_path: Path | str) -> dict[str, torch.Tensor]:
    """Load a side-branch state dict from ``.safetensors`` or ``.pt``/``.ckpt``."""
    p = Path(ckpt_path)
    if p.suffix.lower() == ".safetensors":
        raw = load_safetensors(str(p), device="cpu")
    else:
        obj = torch.load(str(p), map_location="cpu", weights_only=False)
        raw = obj["sidebranch_state_dict"] if isinstance(obj, dict) and "sidebranch_state_dict" in obj else obj
    out: dict[str, torch.Tensor] = {}
    for k, v in raw.items():
        if not torch.is_tensor(v):
            continue
        ks = str(k)
        if ks.startswith("nn."):
            ks = ks[3:]
        out[ks] = v
    return out


def make_weight_soup(
    ckpt_paths: list[Path | str],
    weights: list[float] | None = None,
) -> dict[str, torch.Tensor]:
    """Average identically-keyed side-branch checkpoints in FP32, cast back to the source dtype."""
    sds = [_load_sidebranch_sd(p) for p in ckpt_paths]
    if weights is None:
        weights = [1.0 / len(sds)] * len(sds)
    if len(weights) != len(sds) or abs(sum(weights) - 1.0) > 1e-6:
        raise ValueError("weights must match the number of checkpoints and sum to 1.0")
    keys = list(sds[0].keys())
    for sd in sds[1:]:
        if list(sd.keys()) != keys:
            raise ValueError("side-branch state_dict keys mismatch; cannot soup these checkpoints")
    out: dict[str, torch.Tensor] = {}
    for k in keys:
        acc = torch.zeros_like(sds[0][k], dtype=torch.float32)
        for w, sd in zip(weights, sds):
            acc.add_(sd[k].float(), alpha=float(w))
        out[k] = acc.to(sds[0][k].dtype)
    return out


class SiteHeadV15SideBranch:
    """Swap-in site head that leaves the generative trunk bit-exact."""

    def __init__(self, sidebranch_sd: dict[str, torch.Tensor], device: torch.device | str = "cuda") -> None:
        self.device = torch.device(device)
        self.sidebranch_sd = {k: v.detach().to(self.device) for k, v in sidebranch_sd.items()}
        self._backup: dict[str, torch.Tensor] | None = None

    @classmethod
    def from_checkpoint(cls, ckpt_path: Path | str, device: torch.device | str = "cuda") -> "SiteHeadV15SideBranch":
        return cls(_load_sidebranch_sd(ckpt_path), device=device)

    def keys(self) -> list[str]:
        return sorted(self.sidebranch_sd)

    @contextmanager
    def activate(self, model: torch.nn.Module) -> Iterator[torch.nn.Module]:
        """Temporarily copy the side-branch tensors into ``model.nn``, restoring originals on exit."""
        from ._runtime.blocks import invalidate_fused_weights

        params = dict(model.nn.named_parameters())
        missing = [k for k in self.sidebranch_sd if k not in params]
        if missing:
            raise KeyError(f"side-branch keys not found in model.nn: {missing[:5]}")
        backup = {k: params[k].detach().clone() for k in self.sidebranch_sd}
        try:
            with torch.no_grad():
                for k, v in self.sidebranch_sd.items():
                    params[k].copy_(v.to(dtype=params[k].dtype, device=params[k].device))
            invalidate_fused_weights(model.nn, refresh=True)
            yield model
        finally:
            with torch.no_grad():
                for k, orig in backup.items():
                    params[k].copy_(orig)
            invalidate_fused_weights(model.nn, refresh=True)

    @torch.no_grad()
    def predict_sites(
        self,
        model: torch.nn.Module,
        batch: dict[str, Any],
        vmask: torch.Tensor | None = None,
        *,
        num_classes: int = 4,
        n_recycle: int = 1,
        autocast_bf16: bool = True,
    ) -> torch.Tensor:
        """Return per-residue ``[N_prot, 3]`` site logits for ppi / ligand / nucleic.

        The trunk's own weights are restored before this returns, so subsequent sampling is
        unaffected even if the call raises.
        """
        dev = self.device
        was_train = model.training
        model.eval()
        try:
            bgpu = {k: (v.to(dev, non_blocking=True) if torch.is_tensor(v) else v) for k, v in batch.items()}
            if "coords_nm" not in bgpu and "coords" in bgpu:
                bgpu["coords_nm"] = bgpu["coords"] / 10.0
            if "coord_mask" not in bgpu and "atom37_mask" in bgpu:
                bgpu["coord_mask"] = bgpu["atom37_mask"]
            bsz = bgpu["padding_mask"].shape[0]
            use_amp = autocast_bf16 and dev.type == "cuda"

            with self.activate(model):
                ctx = torch.amp.autocast("cuda", dtype=torch.bfloat16) if use_amp else _nullcontext()
                with ctx:
                    inp = model.add_clean_samples(bgpu)
                    inp["x_t"] = {dm: inp["x_1"][dm].detach() for dm in model.fm.data_modes}
                    inp["t"] = {dm: torch.ones((bsz,), device=dev, dtype=torch.float32) for dm in model.fm.data_modes}
                    inp["func_cond_ids"] = torch.zeros((bsz, _max_func_cond(model)), device=dev, dtype=torch.long)
                    nn_out = model.call_nn(inp, n_recycle=n_recycle)
                    logits = nn_out["function"]["site_logits"]
            if vmask is not None:
                return logits[0, vmask.to(logits.device), :3].float()
            return logits[..., :3].float()
        finally:
            if was_train:
                model.train()

    @torch.no_grad()
    def verify_bit_exact(self, model: torch.nn.Module) -> dict[str, float]:
        """Confirm the side branch is a no-op on the trunk: max |delta| over every ``model.nn`` tensor."""
        params = dict(model.nn.named_parameters())
        before = {k: v.detach().clone() for k, v in params.items()}
        with self.activate(model):
            pass
        max_diff = 0.0
        for k, v in params.items():
            max_diff = max(max_diff, float((v.detach() - before[k]).abs().max().item()))
        return {"max_abs_diff": max_diff, "n_tensors_checked": float(len(before))}


def _max_func_cond(model: torch.nn.Module) -> int:
    try:
        from .function import MAX_FUNC_COND

        return int(MAX_FUNC_COND)
    except Exception:  # pragma: no cover
        return int(getattr(model, "max_func_cond", 32))


class _nullcontext:
    def __enter__(self) -> None:
        return None

    def __exit__(self, *exc: object) -> bool:
        return False
