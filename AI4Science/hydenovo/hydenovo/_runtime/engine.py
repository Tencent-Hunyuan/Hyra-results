"""Standalone HyDeNovoEngine replacing upstream ``rfproteina.proteina.Proteina``.

Pure PyTorch ``nn.Module`` with zero Lightning, Hydra, WandB, Rich, or AtomWorks
dependencies. Preserves exact ``state_dict`` keys (``nn.*``, ``autoencoder.*``) and
optional interoperability with ``atom_array_batch`` when ``rfproteina`` is installed.
"""
from __future__ import annotations

import contextlib
import logging
from typing import Any, Literal

import torch
import torch.nn as nn
from torch import Tensor

from .autoencoder import BioVAVAEAutoEncoder
from .conditions import C_CRDGRP, C_SEQ
from .coors import nm_to_ang, trans_nm_to_atom37
from .feature_factory import FoldEmbeddingSeqFeat
from .flow_matcher import (
    RESAMPLED_FORWARD_MARGINAL,
    ProductSpaceFlowMatcher,
    build_partial_schedule,
    resolve_inverse_folding_method,
    resolve_partial_t,
)
from .model_masks import compute_ae_masks
from .structure_io import decode_sequence
from .transformer import LocalLatentsTransformer
from .vocab import UNIFIED_ATOM37_ENCODING, get_allowed_residue_type_mask, get_atom_mask

logger = logging.getLogger(__name__)


class HyDeNovoEngine(nn.Module):
    """Unified Flow + Bio-VA-VAE inference engine (zero external runtime dependency)."""

    def __init__(
        self,
        cfg_exp: Any,
        *,
        transformer_cls: type[LocalLatentsTransformer] | None = None,
    ) -> None:
        super().__init__()
        self.cfg_exp = cfg_exp
        self.inf_cfg: Any = cfg_exp.get("generation") if isinstance(cfg_exp, dict) else getattr(cfg_exp, "generation", None)
        self.is_inference = True
        self.guidance_model: Any = None

        ae_cfg = cfg_exp.get("autoencoder_config") if isinstance(cfg_exp, dict) else getattr(cfg_exp, "autoencoder_config", None)
        if ae_cfg is not None:
            self.autoencoder: BioVAVAEAutoEncoder | None = BioVAVAEAutoEncoder(ae_cfg)
            for p in self.autoencoder.parameters():
                p.requires_grad = False
            self.latent_dim = int(self.autoencoder.latent_dim)
        else:
            self.autoencoder = None
            pfm = cfg_exp["product_flowmatcher"] if isinstance(cfg_exp, dict) else cfg_exp.product_flowmatcher
            self.latent_dim = int(pfm["local_latents"].get("dim", 32))

        self.fm = ProductSpaceFlowMatcher(cfg_exp)
        nn_cfg = cfg_exp["nn"] if isinstance(cfg_exp, dict) else cfg_exp.nn
        cls = transformer_cls if transformer_cls is not None else LocalLatentsTransformer
        self.nn: LocalLatentsTransformer = cls(**nn_cfg, latent_dim=self.latent_dim)

    @property
    def device(self) -> torch.device:
        return next(self.nn.parameters()).device

    def materialize_non_persistent_buffers(self, device: torch.device | str) -> None:
        """Rebuild non-persistent lookup buffers (required after meta-device instantiation)."""
        dev = torch.device(device)
        if self.autoencoder is not None:
            dec = self.autoencoder.decoder
            dec.register_buffer("allowed_residue_types", get_allowed_residue_type_mask(dev), persistent=False)
            dec.register_buffer("residue_atom_mask", get_atom_mask(dev), persistent=False)
        for mod in self.modules():
            if isinstance(mod, FoldEmbeddingSeqFeat):
                mod.register_buffer("_device_param", torch.tensor(0, device=dev), persistent=False)

    def configure_inference(self, inf_cfg: Any, **kwargs: Any) -> None:
        self.inf_cfg = inf_cfg
        self.is_inference = bool(kwargs.get("is_inference", True))

    def call_nn(self, batch: dict[str, Any], n_recycle: int) -> dict[str, dict[str, Tensor]]:
        batch["n_recycle"] = n_recycle
        return self.nn(batch)

    def predict_for_sampling(
        self,
        batch: dict[str, Any],
        mode: Literal["full", "ucond"],
        recycle_depth: int,
    ) -> dict[str, dict[str, Tensor]]:
        inf = self.inf_cfg or {}
        batch["condition_on_recycle_remaining"] = bool(inf.get("condition_on_recycle_remaining", True))
        if mode == "full":
            return self.call_nn(batch, n_recycle=recycle_depth)
        if mode == "ucond":
            uncond_batch = {k: v for k, v in batch.items() if k not in {"cath_code", "x_motif"}}
            return self.call_nn(uncond_batch, n_recycle=recycle_depth)
        raise OSError(f"Unsupported sampling mode: {mode!r}")

    def recycle_depths(self, nsteps: int, full_nsteps: int | None = None) -> tuple[int, ...]:
        full_nsteps = nsteps if full_nsteps is None else full_nsteps
        cfg = self.inf_cfg or {}
        schedule = cfg.get("n_recycle_schedule")
        if schedule is None:
            depths = (int(cfg.get("n_recycle", 0)),) * nsteps
        else:
            if not getattr(self.nn, "recycle_enabled", False):
                raise ValueError("n_recycle_schedule requires a recycling checkpoint")
            depths = tuple(int(depth) for width, depth in schedule for _ in range(int(width)))
            if len(depths) != full_nsteps:
                raise ValueError(f"recycle schedule expands to {len(depths)} steps; expected {full_nsteps}")
            depths = depths[len(depths) - nsteps :]
        if any(d < 0 for d in depths):
            raise ValueError("recycle depths must be non-negative integers")
        return depths

    def add_clean_samples(self, batch: dict[str, Any]) -> dict[str, Any]:
        batch["x_1"] = {dm: self._get_clean_sample(batch, dm) for dm in self.fm.data_modes}
        return batch

    def _get_clean_sample(self, batch: dict[str, Any], dm: str) -> Tensor:
        if dm == "bb_ca":
            return batch["coords_nm"][:, :, 1, :]
        if dm == "local_latents":
            if self.autoencoder is None:
                b, n_tokens = batch["coords_nm"].shape[:2]
                return torch.zeros(b, n_tokens, self.latent_dim, device=batch["coords_nm"].device)
            out = self.autoencoder.encode(batch)["z_latent"]
            adapter = getattr(self.nn, "latent_adapter", None)
            if adapter is not None and adapter.enabled:
                emit = batch.get("padding_mask")
                if "supports_local_latent" in batch and emit is not None:
                    emit = emit.bool() & batch["supports_local_latent"].bool()
                out = adapter.normalize(out, mask=emit)
            return out
        raise ValueError(f"Unsupported data mode: {dm!r}")

    def preprocess_batch_for_generation(self, batch: dict[str, Any]) -> dict[str, Any]:
        if "coords_nm" not in batch and "coords" in batch:
            batch["coords_nm"] = batch["coords"] / 10.0
        if "coord_mask" not in batch and "atom37_mask" in batch:
            batch["coord_mask"] = batch["atom37_mask"]
        return batch

    def sample_formatting(
        self,
        x: dict[str, Tensor],
        ret_mode: str,
        batch: dict[str, Any],
    ) -> dict[str, Tensor]:
        data_modes = sorted(self.fm.data_modes)
        if data_modes == ["bb_ca"]:
            return self._format_sample_bb_ca(x=x, ret_mode=ret_mode, padding_mask=batch["padding_mask"])
        if data_modes == ["bb_ca", "local_latents"]:
            return self._format_sample_local_latents(x=x, ret_mode=ret_mode, batch=batch)
        raise NotImplementedError(f"Format {ret_mode!r} not implemented for {data_modes}")

    def _format_sample_bb_ca(self, x: dict[str, Tensor], ret_mode: str, padding_mask: Tensor) -> dict[str, Tensor]:
        if ret_mode != "coors37_n_aatype":
            raise NotImplementedError(f"{ret_mode!r} not implemented")
        coors = trans_nm_to_atom37(x["bb_ca"].float()) * padding_mask[..., None, None]
        residue_type = torch.full(coors[..., 0, 0].shape, -1, device=coors.device, dtype=torch.long)
        return {"coors": coors, "residue_type": residue_type, "padding_mask": padding_mask}

    def _format_sample_local_latents(
        self,
        x: dict[str, Tensor],
        ret_mode: str,
        batch: dict[str, Any],
    ) -> dict[str, Tensor]:
        if ret_mode != "coors37_n_aatype":
            raise NotImplementedError(f"{ret_mode!r} not implemented")
        assert self.autoencoder is not None
        adapter = getattr(self.nn, "latent_adapter", None)
        latents = x["local_latents"]
        if adapter is not None and adapter.enabled:
            latents = adapter.denormalize(latents)

        padding_mask = batch["padding_mask"]
        decode_batch = {**batch, "z_latent": latents, "ca_coors_nm": x["bb_ca"]}

        inf_cfg = self.inf_cfg
        cond_on_pred_seq = bool(
            inf_cfg is not None and inf_cfg["args"].get("condition_decoder_on_sequence_prediction", False)
        )
        if cond_on_pred_seq:
            sequence_logits = batch.get("sequence_logits")
            if sequence_logits is None:
                raise ValueError("condition_decoder_on_sequence_prediction enabled, but no sequence logits returned.")
            logits_for_decode = sequence_logits
            if "token_type" in decode_batch:
                allowed = self.autoencoder.decoder.allowed_residue_types[decode_batch["token_type"].long()]
                logits_for_decode = logits_for_decode.masked_fill(~allowed, torch.finfo(logits_for_decode.dtype).min)
            predicted_residue_type = logits_for_decode.argmax(dim=-1)
            seq_cond_mask = decode_batch[C_SEQ.full_name] != UNIFIED_ATOM37_ENCODING.token_to_idx["<M>"]
            _, decoder_emit_mask = compute_ae_masks(decode_batch)
            pred_mask = decoder_emit_mask & ~seq_cond_mask
            decode_batch[C_SEQ.full_name] = torch.where(pred_mask, predicted_residue_type, decode_batch[C_SEQ.full_name])

        coord_groups = decode_batch.get(C_CRDGRP.full_name)
        output_decoder = self.autoencoder.decode(
            decode_batch,
            required_atom_mask=None if coord_groups is None else coord_groups >= 0,
        )
        emit_mask = output_decoder["emit_mask"]
        coors_nm_full = output_decoder["coors_nm"].clone()
        residue_type_full = output_decoder["residue_type"].long()
        atom_mask = output_decoder["atom_mask"].clone()

        no_latent_tokens = (~emit_mask) & padding_mask
        atom_mask[..., 1] |= no_latent_tokens
        coors_nm_full[..., 1, :] = torch.where(no_latent_tokens[..., None], x["bb_ca"], coors_nm_full[..., 1, :])
        residue_type_full = torch.where(emit_mask, residue_type_full, torch.full_like(residue_type_full, -1))

        return {
            "coors": nm_to_ang(coors_nm_full),
            "atom_mask": atom_mask,
            "residue_type": residue_type_full,
            "padding_mask": padding_mask,
        }

    def format_sample_prots(
        self,
        sample_prots: dict[str, Tensor],
        batch: dict[str, Any],
        *,
        insertion_logits: Tensor | None = None,
    ) -> list[dict[str, Any]]:
        """Format decoded tensors into per-sample dicts (with optional AtomArray bridge)."""
        coors = sample_prots["coors"]
        residue_type = sample_prots["residue_type"]
        padding_mask = sample_prots["padding_mask"]
        atom_mask = sample_prots.get("atom_mask")
        n = coors.shape[0]
        example_ids = batch.get("example_id_batch") or [f"sample_{i}" for i in range(n)]

        atom_array_batch = batch.get("atom_array_batch")
        if atom_array_batch is None and isinstance(batch.get("atom_array"), list):
            atom_array_batch = batch["atom_array"]

        has_atom_arrays = (
            atom_array_batch is not None
            and len(atom_array_batch) > 0
            and atom_array_batch[0] is not None
        )
        process_atom_array = None
        if has_atom_arrays:
            try:
                from rfproteina.utils.structure_export import process_single_sample_to_atom_array

                process_atom_array = process_single_sample_to_atom_array
            except ImportError:
                process_atom_array = None

        results: list[dict[str, Any]] = []
        for i in range(n):
            ex_id = example_ids[i % len(example_ids)]
            item: dict[str, Any] = {
                "example_id": ex_id,
                "raw_batch_id": ex_id,
                "coors": coors[i],
                "residue_type": residue_type[i],
                "padding_mask": padding_mask[i],
                "atom_mask": atom_mask[i] if atom_mask is not None else None,
                "sequence": decode_sequence(residue_type[i], padding_mask[i]),
            }
            if process_atom_array is not None and atom_array_batch is not None:
                orig_idx = i % len(atom_array_batch)
                aa_res = process_atom_array(
                    coords=coors[i],
                    residue_type=residue_type[i],
                    padding_mask=padding_mask[i],
                    input_atom_array=atom_array_batch[orig_idx],
                    bb_ca_only=False,
                    atom_mask=atom_mask[i] if atom_mask is not None else None,
                    insertion_logits=insertion_logits[i] if insertion_logits is not None else None,
                )
                item.update(aa_res)
            results.append(item)
        return results

    @torch.no_grad()
    def predict_step(self, batch: dict[str, Any], batch_idx: int = 0) -> list[dict[str, Any]]:
        """Run full or partial flow-matching generation + Bio-VA-VAE decoding."""
        batch = self.preprocess_batch_for_generation(dict(batch))
        inf_args = self.inf_cfg["args"]
        inf_model = self.inf_cfg["model"]
        inverse_folding_method = resolve_inverse_folding_method(inf_args)

        nsamples = int(batch["padding_mask"].shape[0])
        n = int(batch["padding_mask"].shape[1])
        partial_t_dict = resolve_partial_t(inf_args, self.fm, inf_model)

        # Only run the AE encoder when clean x_1 latents are actually needed (partial/inverse folding).
        if len(partial_t_dict) > 0:
            batch = self.add_clean_samples(batch)

        nsteps = int(inf_args["nsteps"])
        frac = inf_args.get("partial_trajectory_fraction_steps", None)
        actual_nsteps = round(frac * nsteps) if partial_t_dict and frac is not None else nsteps
        recycle_depths = self.recycle_depths(actual_nsteps, full_nsteps=nsteps)
        save_traj_every = int(inf_args.get("save_trajectory_every", 0))
        dump_noisy = bool(inf_args.get("dump_noisy_trajectories", False))
        guidance_w = float(inf_args.get("guidance_w", 1.0))

        # Precompute trajectory-invariant static features and unpadded flag ONCE for all steps.
        all_valid = bool(batch["padding_mask"].all().item())
        cache_ctx = (
            self.nn.sampling_cache_context(batch, all_valid=all_valid)
            if guidance_w == 1.0
            else contextlib.nullcontext()
        )
        with cache_ctx:
            if len(partial_t_dict) > 0:
                partial_t_dict.setdefault("bb_ca", 0.0)
                partial_t_dict.setdefault("local_latents", 0.0)
                batched_partial_t = {
                    dm: torch.full((nsamples,), float(pt), device=self.device)
                    for dm, pt in partial_t_dict.items()
                }
                batch = self.fm.corrupt_batch(batch, t=batched_partial_t)
                target_backbone = (
                    batch["x_1"]["bb_ca"].clone() if inverse_folding_method == RESAMPLED_FORWARD_MARGINAL else None
                )
                sim_params = {dm: inf_model[dm]["simulation_step_params"] for dm in self.fm.data_modes}
                partial_ts, partial_gt = build_partial_schedule(
                    partial_t_dict=partial_t_dict,
                    nsteps=actual_nsteps,
                    fm=self.fm,
                    sampling_model_args=inf_model,
                    full_nsteps=nsteps if frac is not None else None,
                )
                gen_samples, _, extra_info = self.fm.partial_simulation(
                    batch=batch,
                    x=batch["x_t"],
                    predict_for_sampling=self.predict_for_sampling,
                    recycle_depths=recycle_depths,
                    nsteps=actual_nsteps,
                    ts=partial_ts,
                    gt=partial_gt,
                    simulation_step_params=sim_params,
                    device=self.device,
                    save_trajectory_every=save_traj_every,
                    dump_noisy_trajectories=dump_noisy,
                    guidance_w=guidance_w,
                    resample_target_backbone=inverse_folding_method == RESAMPLED_FORWARD_MARGINAL,
                    target_backbone=target_backbone,
                )
            else:
                gen_samples, extra_info = self.fm.full_simulation(
                    batch=batch,
                    predict_for_sampling=self.predict_for_sampling,
                    recycle_depths=recycle_depths,
                    nsteps=actual_nsteps,
                    nsamples=nsamples,
                    n=n,
                    sampling_model_args=inf_model,
                    device=self.device,
                    save_trajectory_every=save_traj_every,
                    dump_noisy_trajectories=dump_noisy,
                    guidance_w=guidance_w,
                    guidance_model=self.guidance_model,
                )

        batch["sequence_logits"] = extra_info.get("sequence_logits")
        sample_prots = self.sample_formatting(x=gen_samples, ret_mode="coors37_n_aatype", batch=batch)
        return self.format_sample_prots(
            sample_prots,
            batch,
            insertion_logits=extra_info.get("insertion_logits"),
        )
