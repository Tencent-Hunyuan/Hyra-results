"""Multi-verifier Reciprocal Rank Fusion (RRF) for test-time scaling.

Prevents single-predictor overfitting during best-of-K selection by fusing ranks
across independent structure, sequence, physical, and functional verifiers with
an explicit disagreement penalty and hard steric/degeneracy vetoes.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Sequence

import numpy as np


@dataclass(frozen=True)
class VerifierSpec:
    """Specification for a single candidate-ranking verifier metric."""

    name: str
    higher_is_better: bool = True
    weight: float = 1.0


def _dense_ranks(values: np.ndarray, higher_is_better: bool) -> np.ndarray:
    """Return 1-based deterministic ranks (1 = best) with NaN/Inf sorted last."""
    v = np.asarray(values, dtype=np.float64)
    nan_mask = ~np.isfinite(v)
    fill = -1e18 if higher_is_better else 1e18
    v_clean = np.where(nan_mask, fill, v)
    order = np.argsort(-v_clean if higher_is_better else v_clean, kind="mergesort")
    ranks = np.empty(len(v), dtype=np.float64)
    ranks[order] = np.arange(1, len(v) + 1, dtype=np.float64)
    return ranks


def dual_verifier_rank_fusion(
    candidates: Sequence[dict[str, Any]],
    verifiers: Sequence[VerifierSpec],
    *,
    rrf_k: float = 10.0,
    disagreement_penalty: float = 0.25,
    clash_veto_key: str | None = "has_severe_clash",
    min_seq_entropy: float = 1.6,
) -> list[dict[str, Any]]:
    """Rank candidates via Reciprocal Rank Fusion with disagreement penalty and physical vetoes.

    Each candidate dict carries scalar scores matching ``verifiers`` (for example,
    ``boltz2_iptm``, ``af2_min_ipae``, ``hyff_dE_bind``, ``func_target_prob``),
    along with optional ``has_severe_clash`` and ``seq_entropy`` guards.
    """
    n = len(candidates)
    if n == 0:
        return []
    if len(verifiers) < 1:
        raise ValueError("At least one VerifierSpec is required")

    weights = np.array([float(vs.weight) for vs in verifiers], dtype=np.float64)
    weights = weights / weights.sum()

    ranks_by_v = [
        _dense_ranks(
            np.array([float(c.get(vs.name, float("nan"))) for c in candidates], dtype=np.float64),
            higher_is_better=vs.higher_is_better,
        )
        for vs in verifiers
    ]
    rank_mat = np.stack(ranks_by_v, axis=1)  # [N, V]

    rrf = (weights[None, :] / (float(rrf_k) + rank_mat)).sum(axis=1) * (float(rrf_k) + 1.0)
    rel_spread = (rank_mat.max(axis=1) - rank_mat.min(axis=1)) / max(float(n - 1), 1.0)
    fused = rrf - float(disagreement_penalty) * rel_spread

    vetoed = np.zeros(n, dtype=bool)
    for i, cand in enumerate(candidates):
        if clash_veto_key and bool(cand.get(clash_veto_key, False)):
            vetoed[i] = True
        if "seq_entropy" in cand and float(cand["seq_entropy"]) < float(min_seq_entropy):
            vetoed[i] = True
    fused = np.where(vetoed, fused - 10.0, fused)

    order = np.argsort(-fused, kind="mergesort")
    ranked: list[dict[str, Any]] = []
    for pos, idx in enumerate(order, start=1):
        rec = dict(candidates[int(idx)])
        rec["tts_rank"] = pos
        rec["tts_score"] = round(float(fused[idx]), 5)
        rec["tts_vetoed"] = bool(vetoed[idx])
        rec["tts_verifier_ranks"] = {vs.name: int(rank_mat[idx, j]) for j, vs in enumerate(verifiers)}
        ranked.append(rec)
    return ranked


def simulate_tts_curve(
    target_groups: dict[str, list[dict[str, Any]]],
    verifiers: Sequence[VerifierSpec],
    *,
    ks: Sequence[int] = (1, 2, 4, 8, 16),
    oracle_pass_key: str = "oracle_pass",
    n_bootstrap: int = 200,
    seed: int = 42,
    **fusion_kwargs: Any,
) -> dict[str, dict[str, float]]:
    """Estimate best-of-K pass-rate scaling via bootstrap candidate subsampling per target."""
    rng = np.random.default_rng(seed)
    out: dict[str, dict[str, float]] = {}
    for k in ks:
        rates: list[float] = []
        for _ in range(n_bootstrap):
            n_pass = 0
            n_tot = 0
            for cands in target_groups.values():
                if not cands:
                    continue
                k_eff = min(int(k), len(cands))
                if k_eff == len(cands):
                    sub = cands
                else:
                    idxs = rng.choice(len(cands), size=k_eff, replace=False)
                    sub = [cands[int(i)] for i in idxs]
                top = dual_verifier_rank_fusion(sub, verifiers, **fusion_kwargs)[0]
                n_pass += int(bool(top.get(oracle_pass_key, False)))
                n_tot += 1
            rates.append(n_pass / max(n_tot, 1))
        arr = np.asarray(rates, dtype=np.float64)
        out[f"K={int(k)}"] = {
            "pass_rate_mean": round(float(arr.mean()), 4),
            "pass_rate_std": round(float(arr.std()), 4),
        }
    return out
