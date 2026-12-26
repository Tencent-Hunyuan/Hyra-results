"""HyDeNovo-1.0 NM2-PairFormer flow trunk and bidirectional latent interface adapter.

Built directly on the embedded standalone runtime (:mod:`hydenovo._runtime`), with
optional backward-compatible hook support for external ``rfproteina`` installations:
  - ``LatentInterfaceAdapter``: Per-channel standardization at the Bio-VA-VAE <-> Flow boundary
    stored as persistent buffers inside ``nn.latent_adapter``.
  - ``FusedBiGatedPairReadIn``: Bidirectional row/column pair-to-single read-in via zero-copy
    strided batched GEMMs (eliminating ``[B, N, N, C]`` contiguous transpose copies) and
    conditioning gate, placed on odd trunk blocks following every pair update.
  - ``SwiGLUPairTransition`` + fused Hadamard/additive pair writes + condition modulation on even
    full-TriMul pair-update blocks (with an exact unpadded fast path when ``mask is None``).
  - ``PromptCondSkip``: Deep residual conditioning anchors at mid-trunk and trunk exit.
  - ``ZDistogramHead``: 40-bin symmetrized pair distogram auxiliary supervision head.
  - ProDiT-style 5,120-class function conditioning/prediction and 4-channel site localization.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
from typing import Any, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

from ._runtime.norm import make_norm as _runtime_make_norm
from ._runtime.vocab import TokenType
from .function import FunctionCondEmbedder, FunctionPredHead, FunctionVocabulary, SitePredHead

VALID_ARCH_MODES = ("nm2_pairformer", "axial_hybrid")

HYDENOVO_KEY_MARKERS = (
    "nm_zhead.",
    ".zread.",
    ".fused_zread.",
    ".pair_cond_proj.",
    ".fused_pair_write.",
    "cond_skip_mid.",
    "cond_skip_out.",
    "latent_adapter.",
    ".fused_axial_mix.",
    ".swiglu_pair_trans.",
    "func_embed.",
    "func_head.",
    "site_head.",
)


def _plain_dict(cfg: Any) -> dict[str, Any]:
    if cfg is None:
        return {}
    try:
        from omegaconf import DictConfig, OmegaConf

        if isinstance(cfg, DictConfig):
            return OmegaConf.to_container(cfg, resolve=True)  # type: ignore[return-value]
    except Exception:
        pass
    return dict(cfg)


def _make_norm(dim: int) -> nn.Module:
    return _runtime_make_norm(dim)


def _zero_init_(weight: torch.Tensor) -> None:
    if weight.device.type != "meta":
        nn.init.zeros_(weight)


def parse_arch_mode(raw: str | None = None) -> str:
    val = (os.environ.get("HYDENOVO_ARCH", "") if raw is None else raw).strip().lower()
    if val in ("", "nm2", "nm2_pairformer"):
        return "nm2_pairformer"
    if val in ("axial", "axial_hybrid"):
        return "axial_hybrid"
    raise ValueError(f"Unsupported arch_mode={raw!r}; expected one of {VALID_ARCH_MODES}")


# ---------------------------------------------------------------------------
# Bidirectional Self-Describing Bio-VA-VAE <-> Flow Latent Interface Adapter
# ---------------------------------------------------------------------------


class LatentInterfaceAdapter(nn.Module):
    """Per-channel standardization boundary between frozen Bio-VA-VAE and the flow trunk.

    Persistent buffers ``shift`` and ``scale`` travel inside ``flow.safetensors`` so
    inference requires no external statistics files.
    """

    def __init__(
        self,
        latent_dim: int,
        shift: Sequence[float] | float = 0.0,
        scale: Sequence[float] | float = 1.0,
        enabled: bool = True,
    ) -> None:
        super().__init__()
        self.latent_dim = int(latent_dim)
        self.enabled = bool(enabled)
        sh = (
            torch.full((self.latent_dim,), float(shift), dtype=torch.float32)
            if isinstance(shift, (int, float))
            else torch.tensor(list(shift), dtype=torch.float32)
        )
        sc = (
            torch.full((self.latent_dim,), float(scale), dtype=torch.float32)
            if isinstance(scale, (int, float))
            else torch.tensor(list(scale), dtype=torch.float32)
        )
        if sh.shape != (self.latent_dim,) or sc.shape != (self.latent_dim,):
            raise ValueError(f"Expected ({self.latent_dim},), got shift={sh.shape}, scale={sc.shape}")
        self.register_buffer("shift", sh, persistent=True)
        self.register_buffer("scale", sc.clamp(min=1e-4), persistent=True)

    @classmethod
    def from_json(cls, path: str | Path, latent_dim: int = 32, enabled: bool = True) -> "LatentInterfaceAdapter":
        data = json.loads(Path(path).read_text())
        return cls(
            latent_dim=int(data.get("latent_dim", latent_dim)),
            shift=data["z_mean"],
            scale=data["z_std"],
            enabled=enabled,
        )

    def normalize(self, z: torch.Tensor, mask: torch.Tensor | None = None) -> torch.Tensor:
        if not self.enabled:
            return z
        out = (z - self.shift.to(device=z.device, dtype=z.dtype)) / self.scale.to(device=z.device, dtype=z.dtype)
        return out if mask is None else out * mask.to(dtype=out.dtype)[..., None]

    def denormalize(self, z: torch.Tensor, mask: torch.Tensor | None = None) -> torch.Tensor:
        if not self.enabled:
            return z
        out = z * self.scale.to(device=z.device, dtype=z.dtype) + self.shift.to(device=z.device, dtype=z.dtype)
        return out if mask is None else out * mask.to(dtype=out.dtype)[..., None]


# ---------------------------------------------------------------------------
# NM2-PairFormer Core Modules
# ---------------------------------------------------------------------------


class ZDistogramHead(nn.Module):
    """Symmetrized pair distogram auxiliary head (40 distance bins by default)."""

    def __init__(self, dim_pair: int, nbins: int = 40) -> None:
        super().__init__()
        self.norm = _make_norm(dim_pair)
        self.proj = nn.Linear(dim_pair, int(nbins), bias=False)
        _zero_init_(self.proj.weight)

    def forward(self, z: torch.Tensor) -> torch.Tensor:
        zs = 0.5 * (z + z.transpose(1, 2))
        return self.proj(self.norm(zs))


class FusedBiGatedPairReadIn(nn.Module):
    """Bidirectional row + column pair-to-single read-in using zero-copy strided GEMMs."""

    def __init__(self, dim_pair: int, dim_token: int, dim_cond: int, heads: int = 4) -> None:
        super().__init__()
        self.heads = int(heads)
        self.dim_pair = int(dim_pair)
        self.norm = _make_norm(dim_pair)
        self.attn_rc = nn.Linear(dim_pair, 2 * self.heads, bias=False)
        self.out = nn.Linear(2 * self.heads * dim_pair, dim_token, bias=False)
        self.gate = nn.Linear(dim_cond, dim_token, bias=False)
        _zero_init_(self.out.weight)
        _zero_init_(self.gate.weight)

    def forward(self, z: torch.Tensor, cond: torch.Tensor, mask: torch.Tensor | None) -> torch.Tensor:
        b, n, _, c = z.shape
        h = self.heads
        zn = self.norm(z)
        logits = self.attn_rc(zn).float()
        r_log, c_log = logits.chunk(2, dim=-1)

        if mask is not None:
            m_bool = mask.bool()
            r_log = r_log.masked_fill(~m_bool[:, None, :, None], -1e9)
            c_log = c_log.masked_fill(~m_bool[:, :, None, None], -1e9)
        r_attn = torch.softmax(r_log, dim=2).to(zn.dtype)
        c_attn = torch.softmax(c_log, dim=1).to(zn.dtype)

        # Row pooling: [b*n, h, n] @ [b*n, n, c] -> [b, n, h*c]
        r_w = r_attn.permute(0, 1, 3, 2).reshape(b * n, h, n)
        z_row = zn.reshape(b * n, n, c)
        row_pooled = torch.bmm(r_w, z_row).reshape(b, n, h * c)

        # Column pooling without copying zn.transpose(1, 2).contiguous():
        # zn[bi].transpose(0, 1) has shape [n_j, n_i, c] with strides (c, n*c, 1),
        # accepted directly by cuBLAS strided batched GEMM (and BLAS on CPU).
        c_w = c_attn.permute(0, 2, 3, 1).contiguous()  # [b, n, h, n]
        if b == 1:
            col_pooled = torch.bmm(c_w[0], zn[0].transpose(0, 1)).reshape(1, n, h * c)
        else:
            col_pooled = torch.stack(
                [torch.bmm(c_w[bi], zn[bi].transpose(0, 1)).reshape(n, h * c) for bi in range(b)],
                dim=0,
            )

        feat = torch.cat([row_pooled, col_pooled], dim=-1)
        g = 1.0 + torch.tanh(self.gate(cond))
        out = self.out(feat) * g
        return out if mask is None else out * mask.to(dtype=out.dtype)[..., None]


class PromptCondSkip(nn.Module):
    """Zero-initialized deep residual conditioning anchor preserving fine geometric prompts."""

    def __init__(self, dim_token: int) -> None:
        super().__init__()
        self.norm = _make_norm(dim_token)
        self.proj = nn.Linear(dim_token, dim_token, bias=False)
        _zero_init_(self.proj.weight)

    def forward(self, s0: torch.Tensor, mask: torch.Tensor | None) -> torch.Tensor:
        out = self.proj(self.norm(s0))
        return out if mask is None else out * mask.to(dtype=out.dtype)[..., None]


class SwiGLUPairTransition(nn.Module):
    """Fused SwiGLU pair feed-forward network."""

    def __init__(self, c_z: int, n: int = 2) -> None:
        super().__init__()
        self.c_z = int(c_z)
        self.c_hidden = int(c_z * n)
        self.norm = _make_norm(c_z)
        self.w_gate_val = nn.Linear(c_z, 2 * self.c_hidden, bias=False)
        self.w_out = nn.Linear(self.c_hidden, c_z, bias=False)
        _zero_init_(self.w_out.weight)

    def forward(self, z: torch.Tensor, mask: torch.Tensor | None = None) -> torch.Tensor:
        h = self.norm(z)
        gate, val = self.w_gate_val(h).chunk(2, dim=-1)
        out = self.w_out(F.silu(gate) * val)
        return out if mask is None else out * mask.to(dtype=out.dtype).unsqueeze(-1)


class FusedAxialGatedPairMix(nn.Module):
    """O(N^2 d) bidirectional gated axial pair mixing module (used in axial_hybrid variant)."""

    def __init__(self, c_z: int, heads: int = 8, c_head: int = 48) -> None:
        super().__init__()
        self.c_z = int(c_z)
        self.heads = int(heads)
        self.c_head = int(c_head)
        self.c_inner = self.heads * self.c_head
        self.norm_in = _make_norm(c_z)
        self.proj_vg = nn.Linear(c_z, 2 * self.c_inner, bias=False)
        self.proj_rc = nn.Linear(c_z, 2 * self.heads, bias=False)
        self.norm_out = _make_norm(self.c_inner)
        self.to_out = nn.Linear(self.c_inner, c_z, bias=False)
        _zero_init_(self.to_out.weight)

    def forward(self, z: torch.Tensor, pair_mask: torch.Tensor | None) -> torch.Tensor:
        b, n, _, _ = z.shape
        h, dh, ci = self.heads, self.c_head, self.c_inner
        zn = self.norm_in(z)
        v, gate_raw = self.proj_vg(zn).chunk(2, dim=-1)
        r_log, c_log = self.proj_rc(zn).chunk(2, dim=-1)

        r_f, c_f = r_log.float(), c_log.float()
        if pair_mask is not None:
            pm_bool = pair_mask.bool().unsqueeze(-1)
            r_f = r_f.masked_fill(~pm_bool, -1e9)
            c_f = c_f.masked_fill(~pm_bool, -1e9)
        r_attn = torch.softmax(r_f, dim=2).to(v.dtype)
        c_attn = torch.softmax(c_f, dim=1).to(v.dtype)

        v5 = v.view(b, n, n, h, dh)
        r_w = r_attn.permute(0, 1, 3, 2).reshape(b * n * h, 1, n)
        v_r = v5.permute(0, 1, 3, 2, 4).reshape(b * n * h, n, dh)
        row_ctx = torch.bmm(r_w, v_r).reshape(b, n, ci)

        c_w = c_attn.permute(0, 2, 3, 1).reshape(b * n * h, 1, n)
        v_c = v5.permute(0, 2, 3, 1, 4).reshape(b * n * h, n, dh)
        col_ctx = torch.bmm(c_w, v_c).reshape(b, n, ci)

        rc = row_ctx[:, :, None, :]
        cc = col_ctx[:, None, :, :]
        ctx = rc + cc + rc * cc
        out = self.to_out(self.norm_out(ctx) * torch.sigmoid(gate_raw))
        return out if pair_mask is None else out * pair_mask.to(dtype=out.dtype).unsqueeze(-1)


class FusedAxialPairUpdate(nn.Module):
    """O(N^2) pair update block combining fused hybrid write, axial mix, SwiGLU, and condition mod."""

    def __init__(self, token_dim: int, pair_dim: int, dim_cond: int, heads: int = 8, c_head: int = 48) -> None:
        super().__init__()
        self.layer_norm_in = nn.LayerNorm(token_dim)
        self.fused_pair_write = nn.Linear(token_dim, 4 * pair_dim, bias=False)
        self.pair_cond_proj = nn.Linear(dim_cond, 2 * pair_dim, bias=False)
        _zero_init_(self.pair_cond_proj.weight)
        self.fused_axial_mix = FusedAxialGatedPairMix(pair_dim, heads=heads, c_head=c_head)
        self.swiglu_pair_trans = SwiGLUPairTransition(pair_dim, n=2)

    def forward(
        self,
        x: torch.Tensor,
        pair_rep: torch.Tensor,
        mask: torch.Tensor | None,
        cond: torch.Tensor | None = None,
    ) -> torch.Tensor:
        if mask is None:
            xn = self.layer_norm_in(x)
            pi, pj, ai, aj = self.fused_pair_write(xn).chunk(4, dim=-1)
            pair_rep = pair_rep + pi[:, None, :, :] * pj[:, :, None, :] + ai[:, :, None, :] + aj[:, None, :, :]
            pair_rep = pair_rep + self.fused_axial_mix(pair_rep, None)
            pt_delta = self.swiglu_pair_trans(pair_rep, None)
            if cond is not None:
                c_pool = cond.float().mean(dim=1)
                scale_d, shift_d = self.pair_cond_proj(c_pool.to(pair_rep.dtype)).chunk(2, dim=-1)
                pt_delta = pt_delta * (1.0 + torch.tanh(scale_d))[:, None, None, :] + shift_d[:, None, None, :]
            return pair_rep + pt_delta

        pair_mask = mask[:, None, :] * mask[:, :, None]
        pm = pair_mask.to(dtype=pair_rep.dtype).unsqueeze(-1)
        x = x * mask.to(dtype=x.dtype)[..., None]
        xn = self.layer_norm_in(x)
        pi, pj, ai, aj = self.fused_pair_write(xn).chunk(4, dim=-1)
        pair_rep = (
            pair_rep
            + pi[:, None, :, :] * pj[:, :, None, :]
            + ai[:, :, None, :]
            + aj[:, None, :, :]
        ) * pm
        pair_rep = (pair_rep + self.fused_axial_mix(pair_rep, pair_mask)) * pm
        pt_delta = self.swiglu_pair_trans(pair_rep, pair_mask)
        if cond is not None:
            mf = mask.float().unsqueeze(-1)
            c_pool = (cond.float() * mf).sum(dim=1) / mf.sum(dim=1).clamp(min=1.0)
            scale_d, shift_d = self.pair_cond_proj(c_pool.to(pair_rep.dtype)).chunk(2, dim=-1)
            pt_delta = pt_delta * (1.0 + torch.tanh(scale_d))[:, None, None, :] + shift_d[:, None, None, :]
        return (pair_rep + pt_delta) * pm


# ---------------------------------------------------------------------------
# Integration with Embedded Runtime (and Optional External rfproteina)
# ---------------------------------------------------------------------------

_TRANSFORMER_CLASSES: dict[tuple[str, bool], type] = {}


def _build_runtime_blocks(*, use_external_rfproteina: bool = False):
    if use_external_rfproteina:
        from rfproteina.nn.modules.attn_n_transition import MultiheadAttnAndTransition
        from rfproteina.nn.modules.pair_update import PairReprUpdate
    else:
        from ._runtime.blocks import MultiheadAttnAndTransition, PairReprUpdate

    class HyDeNovoZReadBlock(MultiheadAttnAndTransition):
        def forward(self, x, pair_rep, cond, mask):
            if mask is not None:
                x = x * mask.to(dtype=x.dtype)[..., None]
            x = x + self.fused_zread(pair_rep, cond, mask)
            return super().forward(x, pair_rep, cond, mask)

    class HyDeNovoTriMulPairUpdate(PairReprUpdate):
        def forward(self, x, pair_rep, mask, cond=None):
            use_ckpt = self.checkpoint_tri_mult and torch.is_grad_enabled()
            run = (
                (lambda module, *args: torch.utils.checkpoint.checkpoint(module, *args, use_reentrant=False))
                if use_ckpt
                else (lambda module, *args: module(*args))
            )
            if mask is None:
                xn = self.layer_norm_in(x)
                pi, pj, ai, aj = self.fused_pair_write(xn).chunk(4, dim=-1)
                pair_rep = (
                    pair_rep
                    + pi[:, None, :, :] * pj[:, :, None, :]
                    + ai[:, :, None, :]
                    + aj[:, None, :, :]
                )
                if self.use_tri_mult:
                    pair_rep = pair_rep + run(self.tri_mult_out, pair_rep, None)
                    pair_rep = pair_rep + run(self.tri_mult_in, pair_rep, None)
                tr_out = run(self.swiglu_pair_trans, pair_rep, None)
                if cond is not None:
                    c_pool = cond.float().mean(dim=1)
                    scale_d, shift_d = self.pair_cond_proj(c_pool.to(tr_out.dtype)).chunk(2, dim=-1)
                    tr_out = tr_out * (1.0 + torch.tanh(scale_d))[:, None, None, :] + shift_d[:, None, None, :]
                return pair_rep + tr_out

            pair_mask = mask[:, None, :] * mask[:, :, None]
            pm = pair_mask.to(dtype=pair_rep.dtype).unsqueeze(-1)
            x = x * mask.to(dtype=x.dtype)[..., None]
            xn = self.layer_norm_in(x)
            pi, pj, ai, aj = self.fused_pair_write(xn).chunk(4, dim=-1)
            pair_rep = (
                pair_rep
                + pi[:, None, :, :] * pj[:, :, None, :]
                + ai[:, :, None, :]
                + aj[:, None, :, :]
            ) * pm
            if self.use_tri_mult:
                pair_rep = (pair_rep + run(self.tri_mult_out, pair_rep, pair_mask)) * pm
                pair_rep = (pair_rep + run(self.tri_mult_in, pair_rep, pair_mask)) * pm
            tr_out = run(self.swiglu_pair_trans, pair_rep, pair_mask)
            if cond is not None:
                mf = mask.float().unsqueeze(-1)
                c_pool = (cond.float() * mf).sum(dim=1) / mf.sum(dim=1).clamp(min=1.0)
                scale_d, shift_d = self.pair_cond_proj(c_pool.to(tr_out.dtype)).chunk(2, dim=-1)
                tr_out = tr_out * (1.0 + torch.tanh(scale_d))[:, None, None, :] + shift_d[:, None, None, :]
            return (pair_rep + tr_out) * pm

    return HyDeNovoZReadBlock, HyDeNovoTriMulPairUpdate


def build_hydenovo_transformer_class(
    arch_mode: str = "nm2_pairformer",
    *,
    use_external_rfproteina: bool = False,
):
    """Construct the HyDeNovo-1.0 LocalLatentsTransformer subclass."""
    arch_mode = parse_arch_mode(arch_mode)
    cache_key = (arch_mode, bool(use_external_rfproteina))
    if cache_key in _TRANSFORMER_CLASSES:
        return _TRANSFORMER_CLASSES[cache_key]

    if use_external_rfproteina:
        from rfproteina.nn.local_latents_transformer import LocalLatentsTransformer
    else:
        from ._runtime.transformer import LocalLatentsTransformer

    zread_blk_cls, trimul_pu_cls = _build_runtime_blocks(use_external_rfproteina=use_external_rfproteina)

    class HyDeNovoLocalLatentsTransformer(LocalLatentsTransformer):
        def __init__(self, **kwargs: Any) -> None:
            want_compile = bool(kwargs.get("use_torch_compile", False))
            init_kw = dict(kwargs)
            init_kw["use_torch_compile"] = False
            super().__init__(**init_kw)

            # Ensure embedded norm_type matches the flow trunk config even if external base was used.
            from ._runtime.norm import set_norm_type

            set_norm_type(kwargs.get("norm_type"))

            self.arch_mode = arch_mode
            self.dim_cond = int(kwargs["dim_cond"])
            self.latent_dim = int(kwargs["latent_dim"])

            nm_cfg = _plain_dict(kwargs.get("nm"))
            zh_cfg = _plain_dict(nm_cfg.get("zhead"))
            zr_cfg = _plain_dict(nm_cfg.get("zread"))
            self.nm_zhead = (
                ZDistogramHead(self.pair_repr_dim, int(zh_cfg.get("nbins", 40)))
                if zh_cfg.get("enabled", True)
                else None
            )
            self._nm_pair = None

            ext_cfg = _plain_dict(kwargs.get("hydenovo"))
            lat_cfg = _plain_dict(ext_cfg.get("latent_interface"))
            if lat_cfg.get("enabled", True):
                stats_json = lat_cfg.get("stats_json")
                if stats_json and Path(stats_json).is_file():
                    self.latent_adapter = LatentInterfaceAdapter.from_json(stats_json, self.latent_dim, enabled=True)
                else:
                    self.latent_adapter = LatentInterfaceAdapter(
                        self.latent_dim,
                        shift=lat_cfg.get("shift", 0.0),
                        scale=lat_cfg.get("scale", 1.0),
                        enabled=True,
                    )
            else:
                self.latent_adapter = LatentInterfaceAdapter(self.latent_dim, enabled=False)

            heads = int(zr_cfg.get("heads", 4))
            idx = [
                i + 1
                for i in range(self.nlayers - 1)
                if self.update_pair_repr and self.pair_update_layers[i] is not None
            ]
            for j in idx:
                blk = self.transformer_layers[j]
                blk.fused_zread = FusedBiGatedPairReadIn(
                    self.pair_repr_dim, self.token_dim, self.dim_cond, heads=heads
                )
                blk.__class__ = zread_blk_cls
            self.nm_zread_layers = idx

            if self.update_pair_repr:
                full_trimul_indices = {0, 6, 12} if self.nlayers >= 14 else {0}
                for i in range(self.nlayers - 1):
                    pu = self.pair_update_layers[i]
                    if pu is None:
                        continue
                    if arch_mode == "axial_hybrid" and i not in full_trimul_indices:
                        self.pair_update_layers[i] = FusedAxialPairUpdate(
                            token_dim=self.token_dim,
                            pair_dim=self.pair_repr_dim,
                            dim_cond=self.dim_cond,
                            heads=8,
                            c_head=48,
                        )
                    else:
                        pu.fused_pair_write = nn.Linear(self.token_dim, 4 * self.pair_repr_dim, bias=False)
                        pu.pair_cond_proj = nn.Linear(self.dim_cond, 2 * self.pair_repr_dim, bias=False)
                        _zero_init_(pu.pair_cond_proj.weight)
                        pu.swiglu_pair_trans = SwiGLUPairTransition(self.pair_repr_dim, n=2)
                        if hasattr(pu, "linear_x"):
                            del pu.linear_x
                        if hasattr(pu, "transition_out"):
                            del pu.transition_out
                        pu.__class__ = trimul_pu_cls

            self._cond_skip_mid_idx = max(0, (self.nlayers // 2) - 1)
            self.cond_skip_mid = PromptCondSkip(self.token_dim)
            self.cond_skip_out = PromptCondSkip(self.token_dim)

            func_cfg = _plain_dict(ext_cfg.get("function"))
            self.func_embed = None
            self.func_head = None
            self.site_head = None
            self._func_s = None
            self._func_prot_mask = None
            self._cur_func_c = None
            if func_cfg.get("enabled", True):
                v_func = int(func_cfg.get("vocab_size", 5120))
                term_prior = None
                vocab_path = func_cfg.get("vocab_path") or func_cfg.get("annot_path")
                if vocab_path and Path(vocab_path).is_file():
                    term_prior = FunctionVocabulary.from_file(vocab_path).term_prior
                self.func_embed = FunctionCondEmbedder(v_func, self.token_dim, self.dim_cond)
                self.func_head = FunctionPredHead(self.token_dim, v_func, n_heads=4, term_prior=term_prior)
                self.site_head = SitePredHead(self.token_dim, n_channels=4)

            self.use_torch_compile = want_compile
            if self.use_torch_compile:
                self._setup_compiled_trunk()

        @staticmethod
        def _protein_mask(inp: dict[str, Any], seq_mask: torch.Tensor) -> torch.Tensor:
            tok_type = inp.get("token_type")
            if tok_type is None:
                return seq_mask.bool()
            return seq_mask.bool() & (tok_type == TokenType.PROTEIN)

        def _apply_trunk(
            self,
            s: torch.Tensor,
            z: torch.Tensor,
            c: torch.Tensor,
            trunk_mask: torch.Tensor | None,
            attn_layers: Sequence,
            pair_layers: Sequence,
        ) -> tuple[torch.Tensor, torch.Tensor]:
            if self._cur_func_c is not None:
                c = c + self._cur_func_c
            s0 = s
            for i in range(self.nlayers):
                s = attn_layers[i](s, z, c, trunk_mask)
                if i == self._cond_skip_mid_idx:
                    s = s + self.cond_skip_mid(s0, trunk_mask)
                if self.update_pair_repr and i < self.nlayers - 1 and pair_layers[i] is not None:
                    z = pair_layers[i](s, z, trunk_mask, c)
            s = s + self.cond_skip_out(s0, trunk_mask)
            return s, z

        def _run_trunk(self, inp, s_init, z_init, c, seq_mask, *, trunk_mask=None):
            prot_mask = self._protein_mask(inp, seq_mask)
            self._cur_func_c = None
            if self.func_embed is not None:
                f_add = self.func_embed(inp.get("func_cond_ids"), prot_mask)
                if f_add is not None:
                    s_init = s_init + f_add[0]
                    self._cur_func_c = f_add[1]
            try:
                if use_external_rfproteina:
                    s, z = super()._run_trunk(inp, s_init, z_init, c, seq_mask)
                else:
                    s, z = super()._run_trunk(inp, s_init, z_init, c, seq_mask, trunk_mask=trunk_mask)
            finally:
                self._cur_func_c = None
            if self.nm_zhead is not None and self.training:
                self._nm_pair = z
            if not bool(inp.get("_skip_aux_heads", False)) and (
                self.func_head is not None or self.site_head is not None
            ):
                self._func_s = s
                self._func_prot_mask = prot_mask
            return s, z

        def _forward_impl(self, inp):
            self._nm_pair = None
            self._func_s = None
            self._func_prot_mask = None
            out = super()._forward_impl(inp)
            z, self._nm_pair = self._nm_pair, None
            s_last, self._func_s = self._func_s, None
            pm, self._func_prot_mask = self._func_prot_mask, None
            if z is not None:
                out["pair"] = {"distogram_logits": self.nm_zhead(z)}
            if s_last is not None and (self.func_head is not None or self.site_head is not None):
                fn_out: dict[str, torch.Tensor] = {}
                if self.func_head is not None:
                    fn_out["logits"] = self.func_head(s_last, pm)
                if self.site_head is not None:
                    fn_out["site_logits"] = self.site_head(s_last, pm)
                out["function"] = fn_out
            return out

    _TRANSFORMER_CLASSES[cache_key] = HyDeNovoLocalLatentsTransformer
    return HyDeNovoLocalLatentsTransformer


def wrap_proteina_latent_adapter(proteina_cls) -> None:
    """Wire ``self.nn.latent_adapter`` symmetrically across encode and decode boundaries."""
    orig_get_clean = proteina_cls._get_clean_sample
    orig_format = proteina_cls._format_sample_local_latents

    if not getattr(orig_get_clean, "_hydenovo_latent_wrapped", False):
        def _get_clean_wrapped(self, batch: dict[str, Any], dm: str) -> torch.Tensor:
            out = orig_get_clean(self, batch, dm)
            if dm == "local_latents":
                adapter = getattr(self.nn, "latent_adapter", None)
                if adapter is not None and adapter.enabled:
                    emit = batch.get("padding_mask")
                    if "supports_local_latent" in batch and emit is not None:
                        emit = emit.bool() & batch["supports_local_latent"].bool()
                    out = adapter.normalize(out, mask=emit)
            return out

        _get_clean_wrapped._hydenovo_latent_wrapped = True
        proteina_cls._get_clean_sample = _get_clean_wrapped

    if not getattr(orig_format, "_hydenovo_latent_wrapped", False):
        def _format_wrapped(self, x: dict[str, Any], ret_mode: str, batch: dict[str, Any]):
            adapter = getattr(self.nn, "latent_adapter", None)
            if adapter is not None and adapter.enabled and "local_latents" in x:
                x = dict(x)
                x["local_latents"] = adapter.denormalize(x["local_latents"])
            return orig_format(self, x, ret_mode, batch)

        _format_wrapped._hydenovo_latent_wrapped = True
        proteina_cls._format_sample_local_latents = _format_wrapped


def install_hydenovo_architecture(arch_mode: str = "nm2_pairformer") -> type:
    """Register HyDeNovo-1.0 transformer and latent adapter hooks on ``rfproteina.proteina`` if installed."""
    try:
        import rfproteina.proteina as pm
    except ImportError:
        return build_hydenovo_transformer_class(arch_mode, use_external_rfproteina=False)

    cls = build_hydenovo_transformer_class(arch_mode, use_external_rfproteina=True)
    pm.LocalLatentsTransformer = cls
    wrap_proteina_latent_adapter(pm.Proteina)
    return cls
