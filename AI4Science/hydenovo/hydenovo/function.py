"""ProDiT-style bidirectional functional conditioning, zero-shot prediction, and site localization.

Supports:
  1. ``FunctionVocabulary``: Lightweight 5,120-class GO (MF/BP/CC) + EC + InterPro ontology loaded
     from ``weights/func_vocab.json`` (or a PyTorch annotation table).
  2. ``FunctionCondEmbedder``: Multi-label functional prompt embedder injecting into both single
     representations and global conditioning vectors.
  3. ``FunctionPredHead`` & ``SitePredHead``: Zero-shot multi-label function prediction and
     4-channel per-residue site localization (PPI interface, ligand pocket, nucleic binding,
     metal/catalytic site).
  4. ``function_cfg_context``: Classifier-free guidance (CFG) context manager steering both
     backbone coordinates and Bio-VA-VAE latents toward requested functional terms.
"""
from __future__ import annotations

import contextlib
import json
from pathlib import Path
from typing import Any, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

MAX_FUNC_COND = 32
SITE_CHANNEL_NAMES = (
    "ppi_interface",
    "ligand_pocket",
    "nucleic_binding",
    "metal_or_catalytic",
)


def _make_norm(dim: int) -> nn.Module:
    from ._runtime.norm import make_norm

    return make_norm(dim)


class FunctionVocabulary:
    """5,120-class unified GO / EC / InterPro ontology for inference and CFG prompting."""

    def __init__(
        self,
        vocab: Sequence[str],
        term_kind: Sequence[int] | np.ndarray,
        term_prior: Sequence[float] | torch.Tensor,
    ) -> None:
        self.vocab: list[str] = [str(t) for t in vocab]
        self.vocab_size: int = len(self.vocab)
        self.term_to_idx: dict[str, int] = {t: i + 1 for i, t in enumerate(self.vocab)}
        self.term_kind: np.ndarray = np.asarray(term_kind, dtype=np.int64)
        self.term_prior: torch.Tensor = torch.as_tensor(term_prior, dtype=torch.float32)

    @classmethod
    def from_file(cls, path: str | Path) -> "FunctionVocabulary":
        p = Path(path)
        if p.suffix.lower() == ".json":
            data = json.loads(p.read_text())
            return cls(data["vocab"], data["term_kind"], data["term_prior"])
        data = torch.load(p, map_location="cpu", weights_only=False)
        return cls(data["vocab"], data["term_kind"].numpy(), data["term_prior"].float())

    def encode_terms(self, terms: Sequence[str], max_len: int = MAX_FUNC_COND) -> torch.Tensor:
        """Encode GO/EC/InterPro term strings into a ``[1, max_len]`` 1-based index tensor."""
        idxs = [self.term_to_idx[t] for t in terms if t in self.term_to_idx][:max_len]
        out = torch.zeros((1, max_len), dtype=torch.long)
        if idxs:
            out[0, : len(idxs)] = torch.tensor(idxs, dtype=torch.long)
        return out

    def decode_topk(self, probs: torch.Tensor, top_k: int = 10) -> list[list[tuple[str, float]]]:
        """Convert ``[B, V]`` probabilities to per-example top-k ``(term, prob)`` lists."""
        vals, idx = probs.topk(min(int(top_k), probs.shape[-1]), dim=-1)
        return [
            [(self.vocab[int(i)], float(v)) for v, i in zip(row_v, row_i)]
            for row_v, row_i in zip(vals.cpu(), idx.cpu())
        ]


class FunctionCondEmbedder(nn.Module):
    """Multi-label GO / EC / InterPro conditioning embedder injected into ``s_init`` and ``c``."""

    def __init__(self, vocab_size: int, token_dim: int, dim_cond: int):
        super().__init__()
        self.vocab_size = int(vocab_size)
        self.embedding = nn.Embedding(self.vocab_size + 1, token_dim, padding_idx=0)
        self.cond_proj = nn.Linear(token_dim, dim_cond, bias=False)
        if self.embedding.weight.device.type != "meta":
            nn.init.zeros_(self.embedding.weight)
            nn.init.zeros_(self.cond_proj.weight)

    def forward(
        self,
        func_cond_ids: torch.Tensor | None,
        prot_mask: torch.Tensor,
    ) -> tuple[torch.Tensor, torch.Tensor] | None:
        if func_cond_ids is None:
            return None
        ids = func_cond_ids.clamp(min=0, max=self.vocab_size)
        emb = self.embedding(ids)
        valid = (ids > 0).to(dtype=emb.dtype)
        denom = valid.sum(dim=1, keepdim=True).clamp(min=1.0).sqrt()
        pooled = (emb * valid.unsqueeze(-1)).sum(dim=1) / denom
        pm = prot_mask.to(dtype=pooled.dtype).unsqueeze(-1)
        return pooled.unsqueeze(1) * pm, self.cond_proj(pooled).unsqueeze(1) * pm


class FunctionPredHead(nn.Module):
    """4-head attention-pooled multi-label GO / EC / InterPro prediction head."""

    def __init__(
        self,
        token_dim: int,
        vocab_size: int,
        n_heads: int = 4,
        term_prior: torch.Tensor | None = None,
    ):
        super().__init__()
        if token_dim % n_heads != 0:
            raise ValueError(f"token_dim={token_dim} must be divisible by n_heads={n_heads}")
        self.token_dim = int(token_dim)
        self.vocab_size = int(vocab_size)
        self.n_heads = int(n_heads)
        self.head_dim = self.token_dim // self.n_heads

        self.norm_in = _make_norm(token_dim)
        self.pool_attn = nn.Linear(token_dim, self.n_heads, bias=False)
        self.norm_mid = _make_norm(token_dim)
        self.mlp_in = nn.Linear(token_dim, token_dim, bias=False)
        self.out = nn.Linear(token_dim, self.vocab_size, bias=True)

        if self.out.weight.device.type != "meta":
            nn.init.zeros_(self.out.weight)
            if term_prior is not None and term_prior.numel() == self.vocab_size:
                p = term_prior.float().clamp(min=1e-4, max=0.5)
                bias_init = torch.log(p / (1.0 - p)).clamp(min=-6.5, max=-1.5)
                with torch.no_grad():
                    self.out.bias.copy_(bias_init)
            else:
                nn.init.constant_(self.out.bias, -4.5)

    def forward(self, s: torch.Tensor, prot_mask: torch.Tensor) -> torch.Tensor:
        b, n, d = s.shape
        sn = self.norm_in(s)
        logits = self.pool_attn(sn).float()
        has_prot = prot_mask.any(dim=1)
        safe_mask = torch.where(has_prot[:, None], prot_mask, torch.ones_like(prot_mask))
        logits = logits.masked_fill(~safe_mask.unsqueeze(-1), -1e9)
        attn_w = torch.softmax(logits, dim=1).to(dtype=sn.dtype)

        sn_h = sn.view(b, n, self.n_heads, self.head_dim)
        pooled = (attn_w.unsqueeze(-1) * sn_h).sum(dim=1).reshape(b, d)
        pooled = pooled * has_prot.to(dtype=pooled.dtype).unsqueeze(-1)
        return self.out(F.silu(self.mlp_in(self.norm_mid(pooled))))


class SitePredHead(nn.Module):
    """Per-residue 4-channel functional site localization head."""

    def __init__(self, token_dim: int, n_channels: int = 4):
        super().__init__()
        self.norm = _make_norm(token_dim)
        self.out = nn.Linear(token_dim, int(n_channels), bias=True)
        if self.out.weight.device.type != "meta":
            nn.init.zeros_(self.out.weight)
            nn.init.constant_(self.out.bias, -2.5)

    def forward(self, s: torch.Tensor, prot_mask: torch.Tensor) -> torch.Tensor:
        return self.out(self.norm(s)) * prot_mask.to(dtype=s.dtype).unsqueeze(-1)


def compute_func_loss(
    logits: torch.Tensor,
    tgt_ids: torch.Tensor,
    cond_ids: torch.Tensor | None,
    pred_mask: torch.Tensor,
    t_bb: torch.Tensor,
    *,
    weight: float = 0.25,
    gamma_neg: float = 2.0,
    asl_clip: float = 0.05,
) -> dict[str, torch.Tensor]:
    """Leakage-free Asymmetric Focal BCE (ASL) evaluated strictly on unconditioned terms."""
    b, v = logits.shape
    device = logits.device
    y_pad = torch.zeros((b, v + 1), device=device, dtype=torch.float32)
    y_pad.scatter_(1, tgt_ids.clamp(0, v), 1.0)
    y = y_pad[:, 1:]

    mask_pad = torch.ones((b, v + 1), device=device, dtype=torch.float32)
    if cond_ids is not None:
        mask_pad.scatter_(1, cond_ids.clamp(0, v), 0.0)
    unleaked = mask_pad[:, 1:]

    p = torch.sigmoid(logits.float())
    p_safe = p.clamp(min=1e-6, max=1.0 - 1e-6)
    loss_pos = -y * torch.log(p_safe)
    p_m = (p - asl_clip).clamp(min=0.0, max=1.0 - 1e-6)
    neg_mod = p_m.pow(gamma_neg) if gamma_neg != 2.0 else (p_m * p_m)
    loss_neg = -(1.0 - y) * neg_mod * torch.log((1.0 - p_m).clamp(min=1e-6))

    y_active = y * unleaked
    n_pos = y_active.sum(dim=-1)
    valid_ex = (pred_mask.float() > 0.5) & (n_pos > 0.5)
    raw_asl = ((loss_pos + loss_neg) * unleaked).sum(dim=-1) / n_pos.clamp(min=1.0)
    raw_asl = raw_asl * valid_ex.float()
    snr_w = 0.25 + 0.75 * (t_bb.float() ** 2)
    return {
        "func": float(weight) * raw_asl * snr_w,
        "func_asl": raw_asl.detach(),
    }


@contextlib.contextmanager
def function_cfg_context(
    pl_module: nn.Module,
    vocab: FunctionVocabulary,
    target_terms: Sequence[str],
    cfg_scale: float = 1.5,
):
    """Enable ProDiT classifier-free guidance over GO / EC / InterPro terms during sampling."""
    orig_call_nn = pl_module.call_nn
    cond_row = vocab.encode_terms(target_terms, max_len=MAX_FUNC_COND)
    uncond_row = torch.zeros_like(cond_row)

    def _guided_call_nn(batch: dict[str, Any], *args: Any, **kwargs: Any):
        b = batch["padding_mask"].shape[0]
        device = batch["padding_mask"].device
        cond_ids = cond_row.to(device=device).expand(b, -1)
        if abs(float(cfg_scale) - 1.0) < 1e-6:
            b_cond = dict(batch)
            b_cond["func_cond_ids"] = cond_ids
            return orig_call_nn(b_cond, *args, **kwargs)

        b_cond = dict(batch)
        b_cond["func_cond_ids"] = cond_ids
        b_uncond = dict(batch)
        b_uncond["func_cond_ids"] = uncond_row.to(device=device).expand(b, -1)

        out_c = orig_call_nn(b_cond, *args, **kwargs)
        out_u = orig_call_nn(b_uncond, *args, **kwargs)
        w = float(cfg_scale)
        merged = dict(out_c)
        for dm in ("bb_ca", "local_latents"):
            if dm in out_c and dm in out_u:
                merged[dm] = {
                    k: out_u[dm][k] + w * (out_c[dm][k] - out_u[dm][k])
                    for k in out_c[dm]
                }
        return merged

    pl_module.call_nn = _guided_call_nn  # type: ignore[method-assign]
    try:
        yield
    finally:
        pl_module.call_nn = orig_call_nn  # type: ignore[method-assign]


@torch.no_grad()
def predict_function(
    pl_module: nn.Module,
    batch: dict[str, Any],
    vocab: FunctionVocabulary | None = None,
    top_k: int = 20,
) -> dict[str, Any]:
    """Single-pass zero-shot function prediction and 4-channel site localization at ``t = 1.0``."""
    was_train = pl_module.training
    pl_module.eval()
    try:
        device = batch["padding_mask"].device
        b = batch["padding_mask"].shape[0]
        inp = dict(batch)
        if "coords_nm" not in inp and "coords" in inp:
            inp["coords_nm"] = inp["coords"] / 10.0
        if "coord_mask" not in inp and "atom37_mask" in inp:
            inp["coord_mask"] = inp["atom37_mask"]
        inp = pl_module.add_clean_samples(inp)
        inp["x_t"] = {dm: inp["x_1"][dm] for dm in pl_module.fm.data_modes}
        inp["t"] = {dm: torch.ones((b,), device=device, dtype=torch.float32) for dm in pl_module.fm.data_modes}
        inp["func_cond_ids"] = torch.zeros((b, MAX_FUNC_COND), device=device, dtype=torch.long)
        nn_out = pl_module.call_nn(inp, n_recycle=1)
        fn = nn_out.get("function", {})
        probs = torch.sigmoid(fn["logits"].float()) if "logits" in fn else None
        site_probs = torch.sigmoid(fn["site_logits"].float()) if "site_logits" in fn else None
        result: dict[str, Any] = {
            "probs": probs,
            "site_probs": site_probs,
            "site_channels": SITE_CHANNEL_NAMES,
        }
        if probs is not None and vocab is not None:
            result["top_terms"] = vocab.decode_topk(probs, top_k=top_k)
        return result
    finally:
        if was_train:
            pl_module.train()
