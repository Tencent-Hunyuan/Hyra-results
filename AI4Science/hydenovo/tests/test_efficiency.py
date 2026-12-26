"""Tests for the INT8 W8A8 decoder kernel and the SiteHead-v1.5 side branch.

The INT8 tests that need real Tensor Cores are skipped without CUDA; the CPU fallback path and the
side-branch swap semantics are always exercised.
"""
from __future__ import annotations

import torch
import torch.nn as nn

from hydenovo import (
    FastInt8W8A8Linear,
    SiteHeadV15SideBranch,
    apply_fast_int8_w8a8_decoder,
    int8_weight_bytes,
    is_int8_eligible,
    make_weight_soup,
)
from hydenovo.fast_int8 import TRITON_AVAILABLE
from hydenovo.quantization import fake_quant_int_sr

CUDA = torch.cuda.is_available()


def _fake_quant_w8a8_linear(lin: nn.Linear, x: torch.Tensor) -> torch.Tensor:
    """The reference path this module replaces: eager fake-quant + FP matmul."""
    return torch.nn.functional.linear(
        fake_quant_int_sr(x, bits=8, dim=-1, use_sr=False),
        fake_quant_int_sr(lin.weight, bits=8, dim=-1, use_sr=False),
        lin.bias,
    )


def test_cpu_fallback_matches_fake_quant_reference_exactly():
    """Without CUDA the fallback must reproduce the reference bit-for-bit, not approximately."""
    torch.manual_seed(0)
    lin = nn.Linear(768, 3072, bias=True)
    x = torch.randn(2, 768) * 2.0
    fast = FastInt8W8A8Linear(lin)
    assert torch.equal(fast(x), _fake_quant_w8a8_linear(lin, x))


def test_int8_weight_packing_is_symmetric_per_channel():
    torch.manual_seed(1)
    lin = nn.Linear(256, 128, bias=True)
    fast = FastInt8W8A8Linear(lin)
    assert fast.w_q.dtype == torch.int8
    assert fast.w_q.shape == (128, 256)
    assert int(fast.w_q.abs().max()) <= 127
    # Per-output-channel: at least one entry saturates at +-127 on every row that is not all-zero.
    amax = lin.weight.detach().float().abs().amax(dim=-1)
    saturated = (fast.w_q.abs() == 127).any(dim=-1)
    assert bool(saturated[amax > 1e-6].all())


def test_int8_weight_memory_reduction():
    """Packing must actually shrink the footprint; that is the point of the INT8 path."""
    class TinyAE(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.decoder = nn.Module()
            self.decoder.transformer_layers = nn.ModuleList([nn.Module()])
            self.decoder.transformer_layers[0].mhba = nn.Linear(768, 768)

    ae = TinyAE()
    apply_fast_int8_w8a8_decoder(ae)
    stats = int8_weight_bytes(ae)
    assert stats["int8_bytes"] < stats["bf16_equivalent_bytes"] * 0.60


def test_eligibility_scope_excludes_heads_factories_and_encoder():
    class AE(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.decoder = nn.Module()
            self.decoder.transformer_layers = nn.ModuleList([nn.Module()])
            self.decoder.transformer_layers[0].mhba = nn.Linear(768, 768)
            self.decoder.logit_linear = nn.Linear(768, 147)
            self.decoder.struct_linear = nn.Linear(768, 111)
            self.decoder.init_repr_factory = nn.Linear(214, 768)
            self.decoder.latent_decoder_mean_n_log_scale = nn.Linear(768, 64)
            self.decoder.narrow = nn.Linear(768, 32)
            self.encoder = nn.Module()
            self.encoder.transformer_layers = nn.ModuleList([nn.Module()])
            self.encoder.transformer_layers[0].mhba = nn.Linear(768, 768)

    ae = AE()
    assert is_int8_eligible("decoder.transformer_layers.0.mhba", ae.decoder.transformer_layers[0].mhba)
    for name in (
        "decoder.logit_linear",
        "decoder.struct_linear",
        "decoder.init_repr_factory",
        "decoder.latent_decoder_mean_n_log_scale",
        "decoder.narrow",
    ):
        assert not is_int8_eligible(name, ae.get_submodule(name)), name

    stats = apply_fast_int8_w8a8_decoder(ae)
    assert stats["replaced_linears"] == 1
    # Encoder must stay untouched: it defines the latent space the flow trunk expects.
    assert isinstance(ae.encoder.transformer_layers[0].mhba, nn.Linear)


def test_sitehead_swap_restores_trunk_bit_exactly():
    """`activate` must be a strict no-op on the trunk, even when the body raises."""

    class Trunk(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.transformer_layers = nn.ModuleList([nn.Module(), nn.Module()])
            for i in range(2):
                self.transformer_layers[i].w = nn.Parameter(torch.randn(8, 8))
            self.site_head = nn.Module()
            self.site_head.w = nn.Parameter(torch.randn(4, 8))

    class Wrapper(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.nn = Trunk()

    model = Wrapper()
    sidebranch = {
        "transformer_layers.1.w": torch.randn(8, 8),
        "site_head.w": torch.randn(4, 8),
    }
    branch = SiteHeadV15SideBranch(sidebranch, device="cpu")
    before = {k: v.detach().clone() for k, v in model.nn.named_parameters()}

    with branch.activate(model):
        assert torch.equal(model.nn.site_head.w, sidebranch["site_head.w"])
        assert torch.equal(model.nn.transformer_layers[0].w, before["transformer_layers.0.w"])

    for k, v in model.nn.named_parameters():
        assert torch.equal(v, before[k]), k

    try:
        with branch.activate(model):
            raise RuntimeError("boom")
    except RuntimeError:
        pass
    for k, v in model.nn.named_parameters():
        assert torch.equal(v, before[k]), k


def test_sitehead_verify_bit_exact_reports_zero():
    class Trunk(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.site_head = nn.Module()
            self.site_head.w = nn.Parameter(torch.randn(4, 8))

    class Wrapper(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.nn = Trunk()

    model = Wrapper()
    branch = SiteHeadV15SideBranch({"site_head.w": torch.randn(4, 8)}, device="cpu")
    report = branch.verify_bit_exact(model)
    assert report["max_abs_diff"] == 0.0


def test_sitehead_missing_keys_are_reported():
    class Trunk(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.site_head = nn.Module()
            self.site_head.w = nn.Parameter(torch.randn(4, 8))

    class Wrapper(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.nn = Trunk()

    branch = SiteHeadV15SideBranch({"not_a_real_key": torch.randn(2)}, device="cpu")
    try:
        with branch.activate(Wrapper()):
            pass
    except KeyError as exc:
        assert "not_a_real_key" in str(exc)
    else:  # pragma: no cover
        raise AssertionError("expected KeyError for unknown side-branch key")


def test_weight_soup_requires_matching_keys_and_normalized_weights(tmp_path):
    a = {"w": torch.zeros(2, 2), "b": torch.zeros(2)}
    b = {"w": torch.ones(2, 2) * 4.0, "b": torch.ones(2) * 2.0}
    pa, pb = tmp_path / "a.pt", tmp_path / "b.pt"
    torch.save(a, pa)
    torch.save(b, pb)

    soup = make_weight_soup([pa, pb], [0.5, 0.5])
    assert torch.allclose(soup["w"], torch.full((2, 2), 2.0))
    assert torch.allclose(soup["b"], torch.full((2,), 1.0))

    try:
        make_weight_soup([pa, pb], [0.7, 0.7])
    except ValueError:
        pass
    else:  # pragma: no cover
        raise AssertionError("expected ValueError for unnormalized weights")

    pc = tmp_path / "c.pt"
    torch.save({"w": torch.zeros(2, 2)}, pc)
    try:
        make_weight_soup([pa, pc])
    except ValueError:
        pass
    else:  # pragma: no cover
        raise AssertionError("expected ValueError for mismatched keys")


def test_sitehead_wrapped_checkpoint_format(tmp_path):
    from safetensors.torch import save_file

    p = tmp_path / "branch.pt"
    torch.save({"sidebranch_state_dict": {"nn.site_head.w": torch.ones(2, 2)}}, p)
    branch = SiteHeadV15SideBranch.from_checkpoint(p, device="cpu")
    assert branch.keys() == ["site_head.w"]

    p_st = tmp_path / "branch.safetensors"
    save_file({"site_head.w": torch.ones(2, 2)}, str(p_st))
    branch_st = SiteHeadV15SideBranch.from_checkpoint(p_st, device="cpu")
    assert branch_st.keys() == ["site_head.w"]
    assert torch.equal(branch_st.sidebranch_sd["site_head.w"], torch.ones(2, 2))


class _TinyDecoder(nn.Module):
    def __init__(self) -> None:
        super().__init__()
        self.decoder = nn.Module()
        self.decoder.transformer_layers = nn.ModuleList([nn.Module()])
        self.decoder.transformer_layers[0].mhba = nn.Linear(256, 256, bias=True)


def _reference_decoder_out(ae: nn.Module, x: torch.Tensor) -> torch.Tensor:
    return ae.decoder.transformer_layers[0].mhba(x)


@torch.no_grad()
def test_int8_tensor_core_path_matches_fake_quant_within_tolerance():
    """On CUDA, INT32 accumulation should track the fake-quant reference to ~1e-2 relative."""
    if not CUDA or not TRITON_AVAILABLE:
        return
    torch.manual_seed(3)
    lin = nn.Linear(768, 3072, bias=True, device="cuda", dtype=torch.bfloat16)
    x = torch.randn(128, 768, device="cuda", dtype=torch.bfloat16) * 2.0
    fast = FastInt8W8A8Linear(lin).cuda()
    y_fast = fast(x).float()
    y_ref = _fake_quant_w8a8_linear(lin, x).float()
    rel = float((y_fast - y_ref).norm() / (y_ref.norm() + 1e-8))
    assert rel < 1e-2, f"rel_err={rel}"


@torch.no_grad()
def test_int8_tensor_core_handles_tiny_m():
    """torch._int_mm needs M > 16; the padding path must still return the right shape/values."""
    if not CUDA or not TRITON_AVAILABLE:
        return
    torch.manual_seed(4)
    lin = nn.Linear(256, 512, bias=False, device="cuda", dtype=torch.bfloat16)
    fast = FastInt8W8A8Linear(lin).cuda()
    for m in (1, 3, 16, 17):
        x = torch.randn(m, 256, device="cuda", dtype=torch.bfloat16)
        out = fast(x)
        assert out.shape == (m, 512)
        ref = _fake_quant_w8a8_linear(lin, x).float()
        assert float((out.float() - ref).norm() / (ref.norm() + 1e-8)) < 1e-2
