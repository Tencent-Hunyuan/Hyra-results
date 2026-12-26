"""Product-space Euclidean flow matcher, TSR/SDE integrator, and schedules (pure PyTorch).

Derived from RFD4-Proteina (BSD-3-Clause, University of Washington IPD).
Zero Lightning, AtomWorks, or Jaxtyping dependencies.
"""
from __future__ import annotations

from collections.abc import Callable, Sequence
from functools import partial
from typing import Any, Literal

import torch
import torch.nn as nn
from torch import Tensor

from .align import mean_w_mask
from .conditions import C_CRDGRP
from .model_masks import compute_flow_emit_masks

VALID_GROUP_KEYS = ("chain_iid", "pn_unit_iid", "molecule_iid", "coord_group")
RESAMPLED_FORWARD_MARGINAL = "resampled_forward_marginal"
INVERSE_FOLDING_METHODS = {RESAMPLED_FORWARD_MARGINAL}


def compute_tsr_ratio(t: Tensor, tsr_k: float, tsr_sigma: float) -> Tensor:
    snr = t**2 / (1.0 - t) ** 2
    return (snr * tsr_sigma**2 + 1.0) / (snr * tsr_sigma**2 / tsr_k + 1.0)


def vf_to_score(x_t: Tensor, v: Tensor, t: Tensor) -> Tensor:
    num = t[..., None, None] * v - x_t
    den = (1.0 - t)[..., None, None]
    return num / den


def score_to_vf(x_t: Tensor, score: Tensor, t: Tensor) -> Tensor:
    t_exp = t[..., None, None]
    return (x_t + (1.0 - t_exp) * score) / t_exp


def extract_groups(batch: dict) -> dict[str, Tensor | None]:
    crdgrp_atom37 = batch.get(C_CRDGRP.full_name)
    coord_group = crdgrp_atom37.long().max(dim=-1).values if crdgrp_atom37 is not None else None

    def _to_long(key: str) -> Tensor | None:
        v = batch.get(key)
        return v.long() if v is not None else None

    return {
        "chain_iid": _to_long("chain_iid"),
        "pn_unit_iid": _to_long("pn_unit_iid"),
        "molecule_iid": _to_long("molecule_iid"),
        "coord_group": coord_group,
    }


def get_gt(
    t: Tensor,
    mode: str,
    param: float,
    clamp_val: float | None = None,
    eps: float = 1e-2,
) -> Tensor:
    if mode == "ode":
        return torch.zeros_like(t)

    def transform_gt(gt: Tensor, f_pow: float = 1.0) -> Tensor:
        if f_pow == 1.0:
            return gt
        log_gt = torch.log(gt)
        mean_log_gt = torch.mean(log_gt)
        normalized = torch.sigmoid(log_gt - mean_log_gt) ** f_pow
        return torch.exp(torch.logit(normalized, eps=1e-6) + mean_log_gt)

    t = torch.clamp(t, 0.0, 1.0 - 1e-5)
    if mode == "1-t/t":
        gt = (1.0 - t) / (t + eps)
    elif mode == "tan":
        gt = (torch.pi / 2.0) * torch.sin((1.0 - t) * torch.pi / 2.0) / (torch.cos((1.0 - t) * torch.pi / 2.0) + eps)
    elif mode == "1/t":
        gt = 1.0 / (t + eps)
    else:
        raise NotImplementedError(f"gt mode not implemented: {mode!r}")
    gt = transform_gt(gt, f_pow=param)
    return torch.clamp(gt, 0.0, clamp_val)


def _schedule_with_tail_multiplier(
    schedule_fn: Callable[[int], Tensor],
    nsteps: int,
    tail_steps: int,
    multiplier: int,
) -> Tensor:
    if tail_steps < 1:
        raise ValueError("tail_steps must be positive")
    integer_multiplier = int(multiplier)
    if integer_multiplier != multiplier or integer_multiplier < 2:
        raise ValueError("tail_step_multiplier must be an integer >= 2")
    base_steps = nsteps - (integer_multiplier - 1) * tail_steps
    if base_steps < tail_steps:
        raise ValueError("nsteps must be at least tail_steps * tail_step_multiplier")
    fine_steps = base_steps * integer_multiplier
    tail_start = (base_steps - tail_steps) * integer_multiplier
    indices = [*range(0, tail_start, integer_multiplier), *range(tail_start, fine_steps + 1)]
    return schedule_fn(fine_steps)[torch.tensor(indices)]


def get_schedule(
    mode: str,
    nsteps: int,
    *,
    p1: float | None = None,
    eps: float = 1e-5,
    tail_steps: int = 0,
    tail_step_multiplier: int = 1,
) -> Tensor:
    if tail_steps:
        return _schedule_with_tail_multiplier(
            lambda steps: get_schedule(mode, steps, p1=p1, eps=eps),
            nsteps,
            tail_steps,
            tail_step_multiplier,
        )
    if mode == "uniform":
        return torch.linspace(0, 1, nsteps + 1)
    if mode == "power":
        assert p1 is not None
        return torch.linspace(0, 1, nsteps + 1) ** p1
    if mode == "log":
        assert p1 is not None and p1 > 0
        t = 1.0 - torch.logspace(-p1, 0, nsteps + 1).flip(0)
        t = t - torch.min(t)
        return t / torch.max(t)
    raise OSError(f"Schedule mode not recognized: {mode!r}")


def get_schedule_tsr_safe(
    mode: str,
    nsteps: int,
    *,
    p1: float | None = None,
    eps: float = 1e-3,
    tail_steps: int = 0,
    tail_step_multiplier: int = 1,
) -> Tensor:
    if tail_steps:
        return _schedule_with_tail_multiplier(
            lambda steps: get_schedule_tsr_safe(mode, steps, p1=p1, eps=eps),
            nsteps,
            tail_steps,
            tail_step_multiplier,
        )
    if mode == "uniform":
        return torch.linspace(eps, 1, nsteps + 1)
    if mode == "power":
        assert p1 is not None
        return torch.linspace(eps ** (1.0 / p1), 1, nsteps + 1) ** p1
    if mode == "log":
        assert p1 is not None and p1 > 0
        t = 1.0 - torch.logspace(-p1, eps, nsteps + 1).flip(0)
        t = t - (torch.min(t) - eps)
        return t / torch.max(t)
    raise OSError(f"Schedule mode not recognized for TSR: {mode!r}")


class RDNFlowMatcher:
    """Flow matching on ``(R^d)^n`` with optional COM centering and per-group stochastic offsets."""

    def __init__(
        self,
        zero_com_noise: bool = False,
        guidance_enabled: bool = False,
        dim: int = 3,
        stochastic_centering_mode: Literal["none", "x_0", "x_1", "x_t"] = "none",
        stochastic_centering_scale: float | None = None,
        stochastic_centering_scope: Literal["all", "without_absolute_coords", "per_group"] = "without_absolute_coords",
        stochastic_centering_group_keys: list[str] | None = None,
        **kwargs: Any,
    ) -> None:
        self.guidance_enabled = guidance_enabled
        self.dim = int(dim)
        self.zero_com_noise = zero_com_noise
        self.stochastic_centering_mode = stochastic_centering_mode
        self.stochastic_centering_scale = stochastic_centering_scale
        self.stochastic_centering_scope = stochastic_centering_scope
        self.stochastic_centering_group_keys = (
            list(stochastic_centering_group_keys) if stochastic_centering_group_keys else []
        )
        if self.stochastic_centering_scope == "per_group":
            if not self.stochastic_centering_group_keys:
                raise ValueError("stochastic_centering_scope='per_group' requires stochastic_centering_group_keys.")
            invalid = [k for k in self.stochastic_centering_group_keys if k not in VALID_GROUP_KEYS]
            if invalid:
                raise ValueError(f"Invalid stochastic_centering_group_keys: {invalid}")

    def _force_zero_com(self, x: Tensor, emit_mask: Tensor | None = None) -> Tensor:
        if emit_mask is None:
            return x - torch.mean(x, dim=-2, keepdim=True)
        return (x - mean_w_mask(x, emit_mask, keepdim=True)) * emit_mask[..., None]

    def _apply_emit_mask(self, x: Tensor, emit_mask: Tensor | None = None) -> Tensor:
        return x if emit_mask is None else x * emit_mask[..., None]

    def _apply_stochastic_offset(
        self,
        x: Tensor,
        emit_mask: Tensor | None,
        offset_mask: Tensor | None,
        group_ids: Tensor | None = None,
    ) -> Tensor:
        if offset_mask is None:
            return x
        scale = float(self.stochastic_centering_scale or 0.0)
        if group_ids is None:
            noise = torch.randn(*x.shape[:-2], x.shape[-1], device=x.device)
            x = x + scale * noise.unsqueeze(-2) * offset_mask[..., None].float()
        else:
            for g in group_ids[offset_mask].unique():
                group_mask_f = (offset_mask & (group_ids == g))[..., None].float()
                noise = torch.randn(*x.shape[:-2], x.shape[-1], device=x.device)
                x = x + scale * noise.unsqueeze(-2) * group_mask_f
        if emit_mask is not None:
            x = x * emit_mask[..., None]
        return x

    def _compose_group_ids(self, groups: dict[str, Tensor | None] | None) -> Tensor:
        groups = groups or {}
        tensors = []
        for k in self.stochastic_centering_group_keys:
            t = groups.get(k)
            if t is None:
                raise ValueError(f"stochastic_centering_group_keys requested {k!r} but it is missing from batch.")
            tensors.append(t.long())
        stacked = torch.stack(tensors, dim=-1)
        flat = stacked.reshape(-1, stacked.shape[-1])
        _, inverse = torch.unique(flat, dim=0, return_inverse=True)
        return inverse.reshape(stacked.shape[:-1])

    def add_stochastic_noise(
        self,
        x: Tensor,
        emit_mask: Tensor | None = None,
        coord_cond_mask: Tensor | None = None,
        groups: dict[str, Tensor | None] | None = None,
    ) -> Tensor:
        offset_mask = (emit_mask & ~coord_cond_mask) if coord_cond_mask is not None else emit_mask
        scope = self.stochastic_centering_scope
        if scope == "all":
            return self._apply_stochastic_offset(x, emit_mask, offset_mask=emit_mask)
        if scope == "without_absolute_coords":
            return self._apply_stochastic_offset(x, emit_mask, offset_mask=offset_mask)
        if scope == "per_group":
            group_ids = self._compose_group_ids(groups)
            return self._apply_stochastic_offset(x, emit_mask, offset_mask=offset_mask, group_ids=group_ids)
        raise ValueError(f"Unknown stochastic_centering_scope: {scope!r}")

    def sample_noise(
        self,
        n: int,
        device: torch.device,
        shape: tuple = (),
        emit_mask: Tensor | None = None,
        training: bool = True,
        coord_cond_mask: Tensor | None = None,
        groups: dict[str, Tensor | None] | None = None,
    ) -> Tensor:
        noise = torch.randn((*shape, n, self.dim), device=device)
        noise = self._apply_emit_mask(noise, emit_mask)
        if self.zero_com_noise:
            noise = self._force_zero_com(noise, emit_mask)
        if self.stochastic_centering_mode == "x_0" and not training:
            noise = self.add_stochastic_noise(noise, emit_mask, coord_cond_mask=coord_cond_mask, groups=groups)
        return noise

    def interpolate(
        self,
        x_0: Tensor,
        x_1: Tensor,
        t: Tensor,
        emit_mask: Tensor | None = None,
        coord_cond_mask: Tensor | None = None,
        groups: dict[str, Tensor | None] | None = None,
    ) -> Tensor:
        x_0, x_1 = self._apply_emit_mask(x_0, emit_mask), self._apply_emit_mask(x_1, emit_mask)
        if self.stochastic_centering_mode == "x_0":
            x_0 = self.add_stochastic_noise(x_0, emit_mask, coord_cond_mask=coord_cond_mask, groups=groups)
        elif self.stochastic_centering_mode == "x_1":
            x_1 = self.add_stochastic_noise(x_1, emit_mask, coord_cond_mask=coord_cond_mask, groups=groups)
        t_exp = t[..., None, None]
        x_t = (1.0 - t_exp) * x_0 + t_exp * x_1
        if self.stochastic_centering_mode == "x_t":
            x_t = self.add_stochastic_noise(x_t, emit_mask, coord_cond_mask=coord_cond_mask, groups=groups)
        return x_t

    def nn_out_add_clean_sample_prediction(
        self, x_t: Tensor, t: Tensor, emit_mask: Tensor, nn_out: dict[str, Tensor]
    ) -> dict[str, Tensor]:
        t_exp = t[..., None, None]
        if "x_1" not in nn_out:
            if "v" in nn_out:
                nn_out["x_1"] = x_t + (1.0 - t_exp) * nn_out["v"]
            else:
                raise OSError(f"Cannot compute x_1 from keys {list(nn_out.keys())}")
        nn_out["x_1"] = nn_out["x_1"] * emit_mask[..., None]
        return nn_out

    def nn_out_add_simulation_tensor(
        self, x_t: Tensor, t: Tensor, emit_mask: Tensor, nn_out: dict[str, Tensor]
    ) -> dict[str, Tensor]:
        t_exp = t[..., None, None]
        if "v" not in nn_out:
            if "x_1" in nn_out:
                nn_out["v"] = (nn_out["x_1"] - x_t) / (1.0 - t_exp + 1e-5)
            else:
                raise OSError(f"Cannot compute v from keys {list(nn_out.keys())}")
        nn_out["v"] = nn_out["v"] * emit_mask[..., None]
        return nn_out

    def nn_out_add_guided_simulation_tensor(
        self,
        nn_out: dict[str, Tensor],
        nn_out_ucond: dict[str, Tensor] | None,
        guidance_w: float,
    ) -> dict[str, Tensor]:
        if not self.guidance_enabled:
            return nn_out
        v = nn_out["v"]
        v_ucond = torch.zeros_like(v) if nn_out_ucond is None else nn_out_ucond["v"]
        nn_out["v_guided"] = guidance_w * v + (1.0 - guidance_w) * v_ucond
        return nn_out

    def simulation_step(
        self,
        x_t: Tensor,
        nn_out: dict[str, Tensor],
        t: Tensor,
        dt: float,
        gt: float,
        emit_mask: Tensor,
        simulation_step_params: dict,
    ) -> Tensor:
        sampling_mode = simulation_step_params["sampling_mode"]
        sc_scale_noise = simulation_step_params["sc_scale_noise"]
        t_lim_ode = simulation_step_params["t_lim_ode"]
        t_lim_ode_below = simulation_step_params["t_lim_ode_below"]
        center_every_step = simulation_step_params["center_every_step"]
        tsr_k = simulation_step_params.get("tsr_k", 1.0)
        tsr_sigma = simulation_step_params.get("tsr_sigma", 1.0)

        t_element = t.flatten()[0]
        v = nn_out["v_guided"] if self.guidance_enabled else nn_out["v"]
        endpoint_score_scale = 1.5

        if sampling_mode == "vf":
            delta_x = v * dt
        elif sampling_mode == "sc":
            score = vf_to_score(x_t, v, t)
            if t_element > t_lim_ode:
                delta_x = score_to_vf(x_t, score * endpoint_score_scale, t) * dt
            else:
                eps = torch.randn(x_t.shape, dtype=x_t.dtype, device=x_t.device)
                std_eps = torch.sqrt(torch.as_tensor(2 * gt * sc_scale_noise * dt))
                delta_x = (v + gt * score) * dt + std_eps * eps
        elif sampling_mode == "vf_tsr":
            tsr_ratio = compute_tsr_ratio(t_element, tsr_k, tsr_sigma)
            if t_element == 0.0:
                delta_x = torch.zeros_like(v)
            else:
                score = vf_to_score(x_t, v, t)
                scaled_score = score * tsr_ratio
                v_scaled = score_to_vf(x_t, scaled_score, t)
                if t_element > t_lim_ode or t_element < t_lim_ode_below:
                    delta_x = v_scaled * dt
                else:
                    eps = torch.randn(x_t.shape, dtype=x_t.dtype, device=x_t.device)
                    std_eps = torch.sqrt(torch.as_tensor(2 * gt * sc_scale_noise * dt))
                    delta_x = (v_scaled + gt * scaled_score) * dt + std_eps * eps
        else:
            raise ValueError(f"Invalid sampling mode {sampling_mode!r}")

        x_next = self._apply_emit_mask(x_t + delta_x, emit_mask)
        if center_every_step:
            x_next = self._force_zero_com(x_next, emit_mask)
        return x_next


FLOW_MATCHER_FACTORY = {
    "bb_ca": RDNFlowMatcher,
    "local_latents": RDNFlowMatcher,
}


def sample_noised_target_backbone(
    fm: "ProductSpaceFlowMatcher",
    batch: dict,
    target_backbone: Tensor,
    t_bb: Tensor,
) -> Tensor:
    bb_ca_emit_mask = compute_flow_emit_masks(batch)["bb_ca"]
    coord_cond_mask = batch.get("coord_cond_mask")
    groups = extract_groups(batch)
    batch_shape = target_backbone.shape[:-2]
    n = target_backbone.shape[-2]
    backbone_matcher = fm.base_flow_matchers["bb_ca"]
    x_0 = backbone_matcher.sample_noise(
        n=n,
        shape=batch_shape,
        emit_mask=bb_ca_emit_mask,
        device=target_backbone.device,
        training=True,
        coord_cond_mask=coord_cond_mask,
        groups=groups,
    )
    return backbone_matcher.interpolate(
        x_0=x_0,
        x_1=target_backbone,
        t=t_bb,
        emit_mask=bb_ca_emit_mask,
        coord_cond_mask=coord_cond_mask,
        groups=groups,
    )


class ProductSpaceFlowMatcher(nn.Module):
    """Joint flow matcher over ``bb_ca`` and ``local_latents``."""

    def __init__(self, cfg_exp: Any) -> None:
        super().__init__()
        self.cfg_exp = cfg_exp
        pfm = cfg_exp["product_flowmatcher"] if isinstance(cfg_exp, dict) else cfg_exp.product_flowmatcher
        self.data_modes = list(pfm)
        self.base_flow_matchers: dict[str, RDNFlowMatcher] = {
            m: FLOW_MATCHER_FACTORY[m](**pfm[m]) for m in self.data_modes
        }

    def apply_flow_emit_masks(self, x: dict[str, Tensor], batch: dict) -> dict[str, Tensor]:
        emit_masks = compute_flow_emit_masks(batch)
        return {mode: value * emit_masks[mode][..., None].to(value.dtype) for mode, value in x.items()}

    def sample_noise(
        self,
        n: int,
        shape: tuple = (),
        device: torch.device | None = None,
        *,
        emit_masks: dict[str, Tensor],
        training: bool = True,
        coord_cond_mask: Tensor | None = None,
        groups: dict[str, Tensor | None] | None = None,
    ) -> dict[str, Tensor]:
        assert device is not None
        return {
            dm: self.base_flow_matchers[dm].sample_noise(
                n=n,
                shape=shape,
                device=device,
                emit_mask=emit_masks[dm],
                training=training,
                coord_cond_mask=coord_cond_mask,
                groups=groups,
            )
            for dm in self.data_modes
        }

    def interpolate(
        self,
        x_0: dict[str, Tensor],
        x_1: dict[str, Tensor],
        t: dict[str, Tensor],
        emit_masks: dict[str, Tensor],
        coord_cond_mask: Tensor | None = None,
        groups: dict[str, Tensor | None] | None = None,
    ) -> dict[str, Tensor]:
        return {
            dm: self.base_flow_matchers[dm].interpolate(
                x_0=x_0[dm],
                x_1=x_1[dm],
                t=t[dm],
                emit_mask=emit_masks[dm],
                coord_cond_mask=coord_cond_mask,
                groups=groups,
            )
            for dm in self.data_modes
        }

    def process_batch(self, batch: dict) -> tuple[dict[str, Tensor], tuple, int, torch.dtype, torch.device]:
        coors_tensor = batch["x_1"]["bb_ca"] if ("x_1" in batch and "bb_ca" in batch["x_1"]) else batch["coords"]
        x_1 = self.apply_flow_emit_masks(batch["x_1"], batch)
        return x_1, tuple(coors_tensor.shape[:-2]), int(coors_tensor.shape[-2]), coors_tensor.dtype, coors_tensor.device

    def corrupt_batch(self, batch: dict, t: dict[str, Tensor]) -> dict:
        x_1, batch_shape, n, _dtype, device = self.process_batch(batch)
        flow_emit_masks = compute_flow_emit_masks(batch)
        coord_cond_mask = batch.get("coord_cond_mask")
        groups = extract_groups(batch)
        x_0 = self.sample_noise(
            n=n,
            shape=batch_shape,
            emit_masks=flow_emit_masks,
            device=device,
            training=True,
            coord_cond_mask=coord_cond_mask,
            groups=groups,
        )
        x_t = self.interpolate(
            x_0=x_0,
            x_1=x_1,
            t=t,
            emit_masks=flow_emit_masks,
            coord_cond_mask=coord_cond_mask,
            groups=groups,
        )
        batch["x_0"] = self.apply_flow_emit_masks(x_0, batch)
        batch["x_1"] = self.apply_flow_emit_masks(x_1, batch)
        batch["x_t"] = self.apply_flow_emit_masks(x_t, batch)
        batch["t"] = t
        return batch

    def simulation_step(
        self,
        x_t: dict[str, Tensor],
        nn_out: dict[str, dict[str, Tensor]],
        t: dict[str, Tensor],
        dt: dict[str, float],
        gt: dict[str, float],
        simulation_step_params: dict[str, dict],
        emit_masks: dict[str, Tensor],
    ) -> dict[str, Tensor]:
        return {
            dm: self.base_flow_matchers[dm].simulation_step(
                x_t=x_t[dm],
                nn_out=nn_out[dm],
                t=t[dm],
                dt=dt[dm],
                gt=gt[dm],
                simulation_step_params=simulation_step_params[dm],
                emit_mask=emit_masks[dm],
            )
            for dm in self.data_modes
        }

    def nn_out_add_clean_sample_prediction(
        self, batch: dict, nn_out: dict[str, dict[str, Tensor]]
    ) -> dict[str, dict[str, Tensor]]:
        flow_emit_masks = compute_flow_emit_masks(batch)
        for dm in self.data_modes:
            nn_out[dm] = self.base_flow_matchers[dm].nn_out_add_clean_sample_prediction(
                x_t=batch["x_t"][dm],
                t=batch["t"][dm],
                emit_mask=flow_emit_masks[dm],
                nn_out=nn_out[dm],
            )
        return nn_out

    def nn_out_to_clean_sample_prediction(
        self, batch: dict, nn_out: dict[str, dict[str, Tensor]]
    ) -> dict[str, Tensor]:
        nn_out = self.nn_out_add_clean_sample_prediction(batch=batch, nn_out=nn_out)
        return {dm: nn_out[dm]["x_1"] for dm in self.data_modes}

    def nn_out_add_simulation_tensor(
        self, batch: dict, nn_out: dict[str, dict[str, Tensor]]
    ) -> dict[str, dict[str, Tensor]]:
        flow_emit_masks = compute_flow_emit_masks(batch)
        for dm in self.data_modes:
            nn_out[dm] = self.base_flow_matchers[dm].nn_out_add_simulation_tensor(
                x_t=batch["x_t"][dm],
                t=batch["t"][dm],
                emit_mask=flow_emit_masks[dm],
                nn_out=nn_out[dm],
            )
        return nn_out

    def nn_out_add_guided_simulation_tensor(
        self,
        nn_out: dict[str, dict[str, Tensor]],
        nn_out_ucond: dict[str, dict[str, Tensor]] | None,
        guidance_w: float,
    ) -> dict[str, dict[str, Tensor]]:
        for dm in self.data_modes:
            nn_out[dm] = self.base_flow_matchers[dm].nn_out_add_guided_simulation_tensor(
                nn_out=nn_out[dm],
                nn_out_ucond=nn_out_ucond[dm] if nn_out_ucond else None,
                guidance_w=guidance_w,
            )
        return nn_out

    def get_clean_pred_n_guided_vector(
        self,
        batch: dict,
        predict_for_sampling: Callable,
        guidance_w: float,
    ) -> dict[str, dict[str, Tensor]]:
        def _run(mode: str) -> dict[str, dict[str, Tensor]]:
            nn_out_dict = predict_for_sampling(batch, mode=mode)
            nn_out_dict = self.nn_out_add_clean_sample_prediction(batch, nn_out_dict)
            return self.nn_out_add_simulation_tensor(batch, nn_out_dict)

        nn_out = _run("full")
        nn_out_ucond = _run("ucond") if guidance_w != 1.0 else None
        return self.nn_out_add_guided_simulation_tensor(nn_out=nn_out, nn_out_ucond=nn_out_ucond, guidance_w=guidance_w)

    def sample_schedule(
        self, nsteps: int, sampling_model_args: dict[str, Any]
    ) -> tuple[dict[str, Tensor], dict[str, Tensor]]:
        ts: dict[str, Tensor] = {}
        for dm in self.data_modes:
            ssp = sampling_model_args[dm]["simulation_step_params"]
            schedule_fn = get_schedule_tsr_safe if ssp["sampling_mode"] == "vf_tsr" else get_schedule
            sargs = sampling_model_args[dm]["schedule"]
            ts[dm] = schedule_fn(
                mode=sargs["mode"],
                nsteps=int(nsteps),
                p1=sargs["p"],
                tail_steps=sargs.get("tail_steps", 0),
                tail_step_multiplier=sargs.get("tail_step_multiplier", 1),
            )
        gt: dict[str, Tensor] = {}
        for dm in self.data_modes:
            gargs = sampling_model_args[dm]["gt"]
            ssp = sampling_model_args[dm]["simulation_step_params"]
            g = get_gt(t=ts[dm][:-1], mode=gargs["mode"], param=gargs["p"], clamp_val=gargs["clamp_val"])
            if ssp["sampling_mode"] == "vf_tsr":
                g = g / compute_tsr_ratio(ts[dm][:-1], ssp.get("tsr_k", 1.0), ssp.get("tsr_sigma", 1.0)) ** 2
            gt[dm] = g
        return ts, gt

    def full_simulation(
        self,
        batch: dict,
        predict_for_sampling: Callable,
        recycle_depths: Sequence[int],
        nsteps: int,
        nsamples: int,
        n: int,
        sampling_model_args: dict[str, Any],
        device: torch.device,
        save_trajectory_every: int = 0,
        dump_noisy_trajectories: bool = False,
        guidance_w: float = 1.0,
        guidance_model: Callable | None = None,
    ) -> tuple[dict[str, Tensor], dict[str, Any]]:
        if len(recycle_depths) != nsteps:
            raise ValueError(f"expected {nsteps} recycle depths, got {len(recycle_depths)}")
        padding_mask = batch["padding_mask"]
        if padding_mask.dtype != torch.bool or padding_mask.shape != (nsamples, n):
            raise ValueError(f"padding_mask must be bool {(nsamples, n)}, got {padding_mask.dtype} {tuple(padding_mask.shape)}")

        trajectory_steps: list[dict] = []
        ts, gt = self.sample_schedule(nsteps=nsteps, sampling_model_args=sampling_model_args)
        simulation_step_params = {dm: sampling_model_args[dm]["simulation_step_params"] for dm in self.data_modes}

        with torch.no_grad():
            coord_cond_mask = batch.get("coord_cond_mask")
            groups = extract_groups(batch)
            flow_emit_masks = compute_flow_emit_masks(batch)
            x = self.sample_noise(
                n,
                shape=(nsamples,),
                device=device,
                emit_masks=flow_emit_masks,
                training=False,
                coord_cond_mask=coord_cond_mask,
                groups=groups,
            )
            x = self.apply_flow_emit_masks(x, batch)

            nn_out = None
            for step in range(nsteps):
                t = {dm: ts[dm][step] * torch.ones(nsamples, device=device) for dm in self.data_modes}
                dt = {dm: ts[dm][step + 1] - ts[dm][step] for dm in self.data_modes}
                gt_step = {dm: gt[dm][step] for dm in self.data_modes}

                batch["x_t"] = x
                batch["t"] = t
                need_aux = (
                    step == nsteps - 1
                    or guidance_model is not None
                    or (save_trajectory_every > 0 and step % save_trajectory_every == 0)
                )
                batch["_skip_aux_heads"] = not need_aux

                nn_out = self.get_clean_pred_n_guided_vector(
                    batch=batch,
                    predict_for_sampling=partial(predict_for_sampling, recycle_depth=recycle_depths[step]),
                    guidance_w=guidance_w,
                )
                x_1_pred = self.nn_out_to_clean_sample_prediction(batch=batch, nn_out=nn_out)
                x = self.simulation_step(
                    x_t=x,
                    nn_out=nn_out,
                    t=t,
                    dt=dt,
                    gt=gt_step,
                    emit_masks=flow_emit_masks,
                    simulation_step_params=simulation_step_params,
                )
                if guidance_model is not None:
                    delta = guidance_model(
                        x_1_pred=x_1_pred,
                        extra_info={
                            "t": t,
                            "batch": batch,
                            "insertion_logits": nn_out.get("insertion", {}).get("logits"),
                            "sequence_logits": nn_out.get("sequence", {}).get("logits"),
                            "atom_array_batch": batch.get("atom_array"),
                        },
                    )
                    for dm, d in delta.items():
                        x[dm] = x[dm] + d.to(x[dm].dtype)

                x = self.apply_flow_emit_masks(x, batch)

                if save_trajectory_every > 0 and (step % save_trajectory_every == 0 or step == nsteps - 1):
                    snap: dict[str, Any] = {
                        "step": step,
                        "x_1": {dm: x_1_pred[dm].detach().cpu() for dm in x_1_pred},
                        "sequence_logits": (
                            nn_out["sequence"]["logits"].detach().cpu()
                            if "sequence" in nn_out and "logits" in nn_out["sequence"]
                            else None
                        ),
                    }
                    if dump_noisy_trajectories:
                        snap["x_t"] = {dm: x[dm].detach().cpu() for dm in x}
                    trajectory_steps.append(snap)

            batch.pop("_skip_aux_heads", None)
            final_ins = nn_out["insertion"]["logits"].detach() if (nn_out and "insertion" in nn_out) else None
            final_seq = nn_out["sequence"]["logits"].detach() if (nn_out and "sequence" in nn_out) else None
            return x, {
                "trajectory_steps": trajectory_steps,
                "insertion_logits": final_ins,
                "sequence_logits": final_seq,
            }

    def partial_simulation(
        self,
        batch: dict,
        x: dict[str, Tensor],
        predict_for_sampling: Callable,
        recycle_depths: Sequence[int],
        nsteps: int,
        ts: dict[str, Tensor],
        gt: dict[str, Tensor],
        simulation_step_params: dict[str, dict],
        device: torch.device,
        save_trajectory_every: int = 0,
        dump_noisy_trajectories: bool = False,
        guidance_w: float = 1.0,
        resample_target_backbone: bool = False,
        target_backbone: Tensor | None = None,
    ) -> tuple[dict[str, Tensor], dict[str, Tensor] | None, dict[str, Any]]:
        if len(recycle_depths) != nsteps:
            raise ValueError(f"expected {nsteps} recycle depths, got {len(recycle_depths)}")
        nsamples = x[self.data_modes[0]].shape[0]
        trajectory_steps: list[dict] = []
        flow_emit_masks = compute_flow_emit_masks(batch)
        x = self.apply_flow_emit_masks(x, batch)
        if resample_target_backbone:
            target_backbone = (batch["x_1"]["bb_ca"] if target_backbone is None else target_backbone).clone()

        nn_out = None
        x_1_pred = None
        with torch.no_grad():
            if resample_target_backbone:
                assert target_backbone is not None
                x["bb_ca"] = sample_noised_target_backbone(
                    self, batch, target_backbone, ts["bb_ca"][0] * torch.ones(nsamples, device=device)
                )
            for step in range(nsteps):
                t = {dm: ts[dm][step] * torch.ones(nsamples, device=device) for dm in self.data_modes}
                dt = {dm: ts[dm][step + 1] - ts[dm][step] for dm in self.data_modes}
                gt_step = {dm: gt[dm][step] for dm in self.data_modes}
                batch["x_t"] = x
                batch["t"] = t
                need_aux = step == nsteps - 1 or (save_trajectory_every > 0 and step % save_trajectory_every == 0)
                batch["_skip_aux_heads"] = not need_aux

                nn_out = self.get_clean_pred_n_guided_vector(
                    batch=batch,
                    predict_for_sampling=partial(predict_for_sampling, recycle_depth=recycle_depths[step]),
                    guidance_w=guidance_w,
                )
                x_1_pred = self.nn_out_to_clean_sample_prediction(batch=batch, nn_out=nn_out)
                x = self.simulation_step(
                    x_t=x,
                    nn_out=nn_out,
                    t=t,
                    dt=dt,
                    gt=gt_step,
                    emit_masks=flow_emit_masks,
                    simulation_step_params=simulation_step_params,
                )
                if resample_target_backbone:
                    assert target_backbone is not None
                    if step == nsteps - 1:
                        x["bb_ca"] = target_backbone.clone()
                    else:
                        x["bb_ca"] = sample_noised_target_backbone(
                            self, batch, target_backbone, ts["bb_ca"][step + 1] * torch.ones(nsamples, device=device)
                        )
                x = self.apply_flow_emit_masks(x, batch)

                if save_trajectory_every > 0 and (step % save_trajectory_every == 0 or step == nsteps - 1):
                    snap: dict[str, Any] = {
                        "step": step,
                        "x_1": {dm: x_1_pred[dm].detach().cpu() for dm in x_1_pred},
                        "sequence_logits": (
                            nn_out["sequence"]["logits"].detach().cpu()
                            if "sequence" in nn_out and "logits" in nn_out["sequence"]
                            else None
                        ),
                    }
                    if dump_noisy_trajectories:
                        snap["x_t"] = {dm: x[dm].detach().cpu() for dm in x}
                    trajectory_steps.append(snap)

        batch.pop("_skip_aux_heads", None)
        final_ins = nn_out["insertion"]["logits"].detach() if (nn_out and "insertion" in nn_out) else None
        final_seq = nn_out["sequence"]["logits"].detach() if (nn_out and "sequence" in nn_out) else None
        return x, x_1_pred, {
            "trajectory_steps": trajectory_steps,
            "insertion_logits": final_ins,
            "sequence_logits": final_seq,
        }


def resolve_inverse_folding_method(cfg_args: Any) -> str | None:
    if not cfg_args.get("inverse_folding", False):
        return None
    method = cfg_args.get("inverse_folding_method", RESAMPLED_FORWARD_MARGINAL)
    if method not in INVERSE_FOLDING_METHODS:
        raise ValueError(f"Unsupported inverse_folding_method={method!r}")
    return method


def _validate_partial_t(partial_t_dict: dict[str, float]) -> dict[str, float]:
    bad = {dm: t for dm, t in partial_t_dict.items() if t >= 1.0}
    if bad:
        raise ValueError(f"Partial-diffusion start time must be < 1, got {bad}")
    return partial_t_dict


def resolve_partial_t(
    cfg_args: Any,
    fm: ProductSpaceFlowMatcher,
    sampling_model_args: dict[str, Any],
    ref_nsteps: int = 10000,
) -> dict[str, float]:
    pt_backbone = cfg_args.get("partial_t_backbone", None)
    pt_latent = cfg_args.get("partial_t_latent", None)
    do_couple = cfg_args.get("couple_partial_t", False)
    frac = cfg_args.get("partial_trajectory_fraction_steps", None)
    if resolve_inverse_folding_method(cfg_args) is not None:
        return {"bb_ca": 0.0, "local_latents": 0.0}
    if frac is not None:
        nsteps = int(cfg_args["nsteps"])
        remaining_steps = round(frac * nsteps)
        ref_ts, _ = fm.sample_schedule(nsteps=nsteps, sampling_model_args=sampling_model_args)
        k = nsteps - remaining_steps
        return _validate_partial_t({dm: ref_ts[dm][k].item() for dm in fm.data_modes})
    n_set = (pt_backbone is not None) + (pt_latent is not None)
    if n_set == 0:
        return {}
    if n_set == 2:
        return _validate_partial_t({"bb_ca": float(pt_backbone), "local_latents": float(pt_latent)})
    if not do_couple:
        raise ValueError("Provide both partial_t_backbone and partial_t_latent, or set couple_partial_t=true.")
    ref_ts, _ = fm.sample_schedule(nsteps=ref_nsteps, sampling_model_args=sampling_model_args)
    ref_sched, ref_val = (ref_ts["bb_ca"], pt_backbone) if pt_backbone is not None else (ref_ts["local_latents"], pt_latent)
    above = ref_sched >= ref_val - 1e-6
    k = above.nonzero(as_tuple=True)[0][0].item() if above.any() else ref_nsteps
    return _validate_partial_t({dm: ref_ts[dm][k].item() for dm in fm.data_modes})


def build_partial_schedule(
    partial_t_dict: dict[str, float],
    nsteps: int,
    fm: ProductSpaceFlowMatcher,
    sampling_model_args: dict[str, Any],
    *,
    full_nsteps: int | None = None,
) -> tuple[dict[str, Tensor], dict[str, Tensor]]:
    if full_nsteps is not None:
        full_ts, full_gt = fm.sample_schedule(nsteps=full_nsteps, sampling_model_args=sampling_model_args)
        ts = {dm: full_ts[dm][-(nsteps + 1) :] for dm in fm.data_modes}
        gt = {dm: full_gt[dm][-nsteps:] for dm in fm.data_modes}
        return ts, gt
    nsteps_dense = max(nsteps * 100, 1000)
    dense_ts, _ = fm.sample_schedule(nsteps=nsteps_dense, sampling_model_args=sampling_model_args)
    partial_ts: dict[str, Tensor] = {}
    partial_gt: dict[str, Tensor] = {}
    for dm in fm.data_modes:
        pt = float(partial_t_dict.get(dm, 0.0))
        above = dense_ts[dm] >= pt - 1e-6
        i_start = above.nonzero(as_tuple=True)[0][0].item() if above.any() else nsteps_dense
        n_above = max(nsteps_dense - i_start, 1)
        nsteps_expanded = round(nsteps * nsteps_dense / n_above)
        full_ts, full_gt = fm.sample_schedule(nsteps=nsteps_expanded, sampling_model_args=sampling_model_args)
        partial_ts[dm] = full_ts[dm][-(nsteps + 1) :]
        partial_gt[dm] = full_gt[dm][-nsteps:]
    return partial_ts, partial_gt
