"""Standalone Bio-VA-VAE AutoEncoder (pure PyTorch, zero lightning/wandb/einops).

Preserves exact ``encoder.*`` and ``decoder.*`` state_dict keys matching
``bio_vavae.safetensors`` (699 tensors, 257,174,161 parameters).
"""
from __future__ import annotations

from typing import Any

import torch
import torch.nn as nn

from .blocks import MultiheadAttnAndTransition, PairReprUpdate
from .conditions import C_SEQ
from .feature_factory import FeatureFactory
from .layers import Transition
from .model_masks import compute_ae_masks
from .norm import set_norm_type
from .vocab import UNIFIED_ATOM37_ENCODING, get_allowed_residue_type_mask, get_atom_mask


class EncoderTransformer(nn.Module):
    """Encoder part of Bio-VA-VAE (12-layer transformer)."""

    def __init__(self, **kwargs: Any) -> None:
        super().__init__()
        enc_cfg = kwargs["encoder"]
        set_norm_type(enc_cfg.get("norm_type"))
        self.nlayers = int(enc_cfg["nlayers"])
        self.token_dim = int(enc_cfg["token_dim"])
        self.pair_repr_dim = int(enc_cfg["pair_repr_dim"])
        self.update_pair_repr = bool(enc_cfg["update_pair_repr"])
        self.update_pair_repr_every_n = int(enc_cfg["update_pair_repr_every_n"])
        self.use_tri_mult = bool(enc_cfg["use_tri_mult"])
        self.use_attn_pair_bias = bool(enc_cfg.get("use_attn_pair_bias", True))
        self.normalize_latent = bool(enc_cfg["normalize_latent"])
        self.attention_type = enc_cfg.get("attention_type", "torch")

        self.init_repr_factory = FeatureFactory(
            feats=enc_cfg["feats_seq"],
            dim_feats_out=self.token_dim,
            use_ln_out=False,
            mode="seq",
            **enc_cfg,
        )
        self.cond_factory = FeatureFactory(
            feats=enc_cfg["feats_cond_seq"],
            dim_feats_out=int(enc_cfg["dim_cond"]),
            use_ln_out=False,
            mode="seq",
            **enc_cfg,
        )
        self.transition_c_1 = Transition(int(enc_cfg["dim_cond"]), expansion_factor=2)
        self.transition_c_2 = Transition(int(enc_cfg["dim_cond"]), expansion_factor=2)

        self.pair_rep_factory = (
            FeatureFactory(
                feats=enc_cfg["feats_pair_repr"],
                dim_feats_out=self.pair_repr_dim,
                use_ln_out=False,
                mode="pair",
                **enc_cfg,
            )
            if self.use_attn_pair_bias
            else None
        )

        self.transformer_layers = nn.ModuleList(
            [
                MultiheadAttnAndTransition(
                    dim_token=self.token_dim,
                    dim_pair=self.pair_repr_dim,
                    nheads=int(enc_cfg["nheads"]),
                    dim_cond=int(enc_cfg["dim_cond"]),
                    residual_mha=True,
                    residual_transition=True,
                    parallel_mha_transition=False,
                    use_attn_pair_bias=self.use_attn_pair_bias,
                    use_qkln=bool(enc_cfg["use_qkln"]),
                    attention_type=self.attention_type,
                )
                for _ in range(self.nlayers)
            ]
        )

        if self.update_pair_repr:
            self.pair_update_layers = nn.ModuleList(
                [
                    (
                        PairReprUpdate(
                            token_dim=self.token_dim,
                            pair_dim=self.pair_repr_dim,
                            use_tri_mult=self.use_tri_mult,
                        )
                        if i % self.update_pair_repr_every_n == 0
                        else None
                    )
                    for i in range(self.nlayers - 1)
                ]
            )

        self.latent_decoder_mean_n_log_scale = nn.Sequential(
            nn.LayerNorm(self.token_dim),
            nn.Linear(self.token_dim, int(2 * kwargs["latent_z_dim"]), bias=False),
        )
        self.ln_z = nn.Identity()

    def forward(self, batch: dict[str, torch.Tensor]) -> dict[str, torch.Tensor]:
        attn_mask, emit_mask = compute_ae_masks(batch)
        all_valid = (not self.training) and (not torch.compiler.is_compiling()) and bool(attn_mask.all().item())
        m = None if all_valid else attn_mask

        c = self.cond_factory(batch)
        c = self.transition_c_2(self.transition_c_1(c, m), m)
        seq_f_repr = self.init_repr_factory(batch)
        seqs = seq_f_repr if all_valid else (seq_f_repr * attn_mask[..., None])
        pair_rep = self.pair_rep_factory(batch) if self.pair_rep_factory is not None else None

        for i in range(self.nlayers):
            seqs = self.transformer_layers[i](seqs, pair_rep, c, m)
            if self.update_pair_repr and i < self.nlayers - 1 and self.pair_update_layers[i] is not None:
                pair_rep = self.pair_update_layers[i](seqs, pair_rep, m)

        flat_out = self.latent_decoder_mean_n_log_scale(seqs) * emit_mask[..., None]
        mean, log_scale = torch.chunk(flat_out, chunks=2, dim=-1)
        z = mean + torch.randn_like(log_scale) * torch.exp(log_scale)
        z_pre_ln = z * emit_mask[..., None]
        z = self.ln_z(z) * emit_mask[..., None]
        return {
            "mean": mean,
            "log_scale": log_scale,
            "z_latent": z,
            "z_latent_pre_ln": z_pre_ln,
            "emit_mask": emit_mask,
        }


class DecoderTransformer(nn.Module):
    """Decoder part of Bio-VA-VAE (12-layer transformer -> Atom37 coords + 147-class sequence)."""

    def __init__(self, **kwargs: Any) -> None:
        super().__init__()
        dec_cfg = kwargs["decoder"]
        set_norm_type(dec_cfg.get("norm_type"))
        self.n_residue_types = int(kwargs.get("n_residue_types", UNIFIED_ATOM37_ENCODING.n_tokens))
        if self.n_residue_types != UNIFIED_ATOM37_ENCODING.n_tokens:
            raise ValueError(
                f"AE vocabulary requires {UNIFIED_ATOM37_ENCODING.n_tokens} classes, got {self.n_residue_types}"
            )
        self.register_buffer("allowed_residue_types", get_allowed_residue_type_mask(), persistent=False)
        self.register_buffer("residue_atom_mask", get_atom_mask(), persistent=False)

        self.nlayers = int(dec_cfg["nlayers"])
        self.token_dim = int(dec_cfg["token_dim"])
        self.pair_repr_dim = int(dec_cfg["pair_repr_dim"])
        self.update_pair_repr = bool(dec_cfg["update_pair_repr"])
        self.update_pair_repr_every_n = int(dec_cfg["update_pair_repr_every_n"])
        self.use_tri_mult = bool(dec_cfg["use_tri_mult"])
        self.use_attn_pair_bias = bool(dec_cfg.get("use_attn_pair_bias", True))
        self.use_qkln = bool(dec_cfg["use_qkln"])
        self.attention_type = dec_cfg.get("attention_type", "torch")
        self.abs_coors = bool(dec_cfg.get("abs_coors", True))

        self.init_repr_factory = FeatureFactory(
            feats=dec_cfg["feats_seq"],
            dim_feats_out=self.token_dim,
            use_ln_out=False,
            mode="seq",
            **dec_cfg,
        )
        self.cond_factory = FeatureFactory(
            feats=dec_cfg["feats_cond_seq"],
            dim_feats_out=int(dec_cfg["dim_cond"]),
            use_ln_out=False,
            mode="seq",
            **dec_cfg,
        )
        self.transition_c_1 = Transition(int(dec_cfg["dim_cond"]), expansion_factor=2)
        self.transition_c_2 = Transition(int(dec_cfg["dim_cond"]), expansion_factor=2)

        self.pair_rep_factory = (
            FeatureFactory(
                feats=dec_cfg["feats_pair_repr"],
                dim_feats_out=self.pair_repr_dim,
                use_ln_out=False,
                mode="pair",
                **dec_cfg,
            )
            if self.use_attn_pair_bias
            else None
        )

        self.transformer_layers = nn.ModuleList(
            [
                MultiheadAttnAndTransition(
                    dim_token=self.token_dim,
                    dim_pair=self.pair_repr_dim,
                    nheads=int(dec_cfg["nheads"]),
                    dim_cond=int(dec_cfg["dim_cond"]),
                    residual_mha=True,
                    residual_transition=True,
                    parallel_mha_transition=False,
                    use_attn_pair_bias=self.use_attn_pair_bias,
                    use_qkln=self.use_qkln,
                    attention_type=self.attention_type,
                )
                for _ in range(self.nlayers)
            ]
        )

        if self.update_pair_repr:
            self.pair_update_layers = nn.ModuleList(
                [
                    (
                        PairReprUpdate(
                            token_dim=self.token_dim,
                            pair_dim=self.pair_repr_dim,
                            use_tri_mult=self.use_tri_mult,
                        )
                        if i % self.update_pair_repr_every_n == 0
                        else None
                    )
                    for i in range(self.nlayers - 1)
                ]
            )

        self.logit_linear = nn.Sequential(
            nn.LayerNorm(self.token_dim),
            nn.Linear(self.token_dim, self.n_residue_types, bias=False),
        )
        self.struct_linear = nn.Sequential(
            nn.LayerNorm(self.token_dim),
            nn.Linear(self.token_dim, 37 * 3, bias=False),
        )
        self.atom_presence_linear = nn.Sequential(
            nn.LayerNorm(self.token_dim),
            nn.Linear(self.token_dim, 37, bias=False),
        )
        self._compiled_layers: list[Any] = []

    def compile_decoder(self, *, mode: str = "default", fullgraph: bool = False) -> None:
        self._compiled_layers = [
            torch.compile(layer, mode=mode, fullgraph=fullgraph) for layer in self.transformer_layers
        ]

    def forward(self, input: dict[str, torch.Tensor]) -> dict[str, torch.Tensor]:
        ca_coors_nm = input["ca_coors_nm"]
        attn_mask, emit_mask = compute_ae_masks(input)
        all_valid = (not self.training) and (not torch.compiler.is_compiling()) and bool(attn_mask.all().item())
        m = None if all_valid else attn_mask

        c = self.cond_factory(input)
        c = self.transition_c_2(self.transition_c_1(c, m), m)
        seq_f_repr = self.init_repr_factory(input)
        seqs = seq_f_repr if all_valid else (seq_f_repr * attn_mask[..., None])
        pair_rep = self.pair_rep_factory(input) if self.pair_rep_factory is not None else None

        layers = self._compiled_layers if (self._compiled_layers and not self.training) else self.transformer_layers
        for i in range(self.nlayers):
            seqs = layers[i](seqs, pair_rep, c, m)
            if self.update_pair_repr and i < self.nlayers - 1 and self.pair_update_layers[i] is not None:
                pair_rep = self.pair_update_layers[i](seqs, pair_rep, m)

        logits_out = self.logit_linear(seqs) * emit_mask[..., None]

        if "token_type" in input:
            allowed_res_types = self.allowed_residue_types
            token_type = input["token_type"].long()
            allowed_per_token = allowed_res_types[token_type] | ~emit_mask[..., None]
            logits_out = logits_out.masked_fill(~allowed_per_token, torch.finfo(logits_out.dtype).min)

        coors_flat_nm = self.struct_linear(seqs) * emit_mask[..., None]
        b, n = ca_coors_nm.shape[:2]
        coors_a37_nm = coors_flat_nm.reshape(b, n, 37, 3)

        if self.abs_coors:
            coors_a37_nm[..., 1, :] = coors_a37_nm[..., 1, :] * 0.0 + ca_coors_nm
        else:
            coors_a37_nm[..., 1, :] = coors_a37_nm[..., 1, :] * 0.0
            coors_a37_nm = coors_a37_nm + ca_coors_nm[:, :, None, :]
        coors_a37_nm = coors_a37_nm * emit_mask[..., None, None]

        aatype_max = torch.argmax(logits_out, dim=-1) * emit_mask
        atom_mask = self.residue_atom_mask[aatype_max] & emit_mask[..., None]
        atom_presence_logits = self.atom_presence_linear(seqs)
        predicted_mask = atom_presence_logits > 0
        predicted_mask[..., 1] = True
        atom_mask = atom_mask & predicted_mask

        return {
            "coors_nm": coors_a37_nm,
            "seq_logits": logits_out,
            "emit_mask": emit_mask,
            "aatype_max": aatype_max,
            "atom_mask": atom_mask,
            "atom_presence_logits": atom_presence_logits,
        }


class BioVAVAEAutoEncoder(nn.Module):
    """Standalone inference/training AutoEncoder module (replaces Lightning AutoEncoder)."""

    def __init__(self, cfg_ae: Any) -> None:
        super().__init__()
        self.cfg_ae = cfg_ae
        nn_ae = cfg_ae["nn_ae"] if isinstance(cfg_ae, dict) else cfg_ae.nn_ae
        n_residue_types = nn_ae.get("n_residue_types")
        if n_residue_types != UNIFIED_ATOM37_ENCODING.n_tokens:
            raise ValueError(
                f"AE vocabulary requires {UNIFIED_ATOM37_ENCODING.n_tokens} classes, got {n_residue_types}"
            )
        self.encoder = EncoderTransformer(**nn_ae)
        self.decoder = DecoderTransformer(**nn_ae)
        self.latent_dim = int(nn_ae["latent_z_dim"])

    def encode(self, batch: dict[str, torch.Tensor]) -> dict[str, torch.Tensor]:
        return self.encoder(batch)

    def decode(
        self,
        batch: dict[str, torch.Tensor],
        required_atom_mask: torch.Tensor | None = None,
    ) -> dict[str, torch.Tensor]:
        output_dec = self.decoder(batch)
        emit_mask = output_dec["emit_mask"]
        residue_type = output_dec["aatype_max"]
        if C_SEQ.full_name in batch:
            sequence = batch[C_SEQ.full_name]
            conditioned = (sequence != UNIFIED_ATOM37_ENCODING.token_to_idx["<M>"]) & emit_mask
            residue_type = torch.where(conditioned, sequence, residue_type)
        legal_slots = self.decoder.residue_atom_mask[residue_type]
        predicted_mask = output_dec["atom_presence_logits"] > 0
        predicted_mask[..., 1] = True
        if required_atom_mask is not None:
            predicted_mask = predicted_mask | required_atom_mask
        atom_mask = legal_slots & predicted_mask & emit_mask[..., None]
        coors_nm = output_dec["coors_nm"] * emit_mask[..., None, None] * atom_mask[..., None]
        return {
            "coors_nm": coors_nm,
            "residue_type": residue_type * emit_mask,
            "emit_mask": emit_mask,
            "atom_mask": atom_mask,
        }
