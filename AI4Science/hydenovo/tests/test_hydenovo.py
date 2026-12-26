"""Unit tests for the HyDeNovo-1.0 package."""
from __future__ import annotations

import json
from pathlib import Path

import pytest
import torch
import torch.nn as nn

from hydenovo import (
    FusedAxialPairUpdate,
    FusedBiGatedPairReadIn,
    FunctionCondEmbedder,
    FunctionPredHead,
    FunctionVocabulary,
    LatentInterfaceAdapter,
    PromptCondSkip,
    SitePredHead,
    SwiGLUPairTransition,
    VerifierSpec,
    ZDistogramHead,
    compute_func_loss,
    dual_verifier_rank_fusion,
    fake_quant_fp8_e4m3_rowwise,
    fake_quant_int_sr,
    stochastic_round_bf16,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
WEIGHTS_DIR = REPO_ROOT / "weights"


def test_latent_interface_adapter_exact_inverse():
    torch.manual_seed(0)
    shift = torch.randn(32).tolist()
    scale = (torch.rand(32) + 0.5).tolist()
    adapter = LatentInterfaceAdapter(32, shift=shift, scale=scale, enabled=True)
    z = torch.randn(2, 16, 32)
    mask = torch.ones(2, 16, dtype=torch.bool)
    mask[0, 12:] = False

    zn = adapter.normalize(z, mask=mask)
    zr = adapter.denormalize(zn, mask=mask)
    assert torch.allclose(zr[mask], z[mask], atol=1e-5)
    assert torch.all(zn[~mask] == 0)
    assert torch.all(zr[~mask] == 0)


def test_nm2_pairformer_primitives_shapes_and_zero_init():
    torch.manual_seed(1)
    b, n, ds, dp, dc = 2, 12, 48, 24, 16
    s = torch.randn(b, n, ds)
    z = torch.randn(b, n, n, dp)
    c = torch.randn(b, n, dc)
    mask = torch.ones(b, n, dtype=torch.bool)
    mask[1, 9:] = False

    read_in = FusedBiGatedPairReadIn(dp, ds, dc, heads=4)
    delta_s = read_in(z, c, mask)
    assert delta_s.shape == (b, n, ds)
    assert torch.allclose(delta_s, torch.zeros_like(delta_s))

    skip = PromptCondSkip(ds)
    assert torch.allclose(skip(s, mask), torch.zeros_like(s))

    swiglu = SwiGLUPairTransition(dp, n=2)
    pair_mask = mask[:, None, :] & mask[:, :, None]
    assert torch.allclose(swiglu(z, pair_mask), torch.zeros_like(z))

    zhead = ZDistogramHead(dp, nbins=40)
    logits = zhead(z)
    assert logits.shape == (b, n, n, 40)
    assert torch.allclose(logits, torch.zeros_like(logits))

    axial = FusedAxialPairUpdate(ds, dp, dc, heads=4, c_head=6)
    z_out = axial(s, z, mask, c)
    assert z_out.shape == (b, n, n, dp)
    assert torch.all(z_out[~pair_mask] == 0)


def test_function_vocab_and_prodit_heads():
    vocab = FunctionVocabulary.from_file(WEIGHTS_DIR / "func_vocab.json")
    assert vocab.vocab_size == 5120
    assert "GO:0005524" in vocab.term_to_idx  # ATP binding
    assert "EC:1.1.1.1" in vocab.term_to_idx

    ids = vocab.encode_terms(["GO:0005524", "EC:1.1.1.1"])
    assert ids.shape == (1, 32)
    assert int((ids > 0).sum().item()) == 2

    embedder = FunctionCondEmbedder(vocab.vocab_size, token_dim=32, dim_cond=16)
    prot_mask = torch.ones(2, 10, dtype=torch.bool)
    s_add, c_add = embedder(ids.expand(2, -1), prot_mask)
    assert s_add.shape == (2, 10, 32)
    assert c_add.shape == (2, 10, 16)
    assert torch.allclose(s_add, torch.zeros_like(s_add))

    fhead = FunctionPredHead(32, vocab.vocab_size, n_heads=4, term_prior=vocab.term_prior)
    shead = SitePredHead(32, n_channels=4)
    s = torch.randn(2, 10, 32)
    f_logits = fhead(s, prot_mask)
    s_logits = shead(s, prot_mask)
    assert f_logits.shape == (2, 5120)
    assert s_logits.shape == (2, 10, 4)

    # Leakage-free ASL loss masks out any conditioned terms.
    tgt = torch.zeros(2, 8, dtype=torch.long)
    tgt[:, 0] = ids[0, 0]
    tgt[:, 1] = ids[0, 1]
    loss_uncond = compute_func_loss(f_logits, tgt, None, torch.ones(2), torch.ones(2))
    loss_leaked = compute_func_loss(f_logits, tgt, tgt, torch.ones(2), torch.ones(2))
    assert float(loss_uncond["func"].sum().item()) > 0.0
    assert float(loss_leaked["func"].sum().item()) == 0.0


def test_stochastic_rounding_unbiasedness():
    torch.manual_seed(3)
    x = torch.linspace(-1.5, 1.5, 15)
    rep = x.unsqueeze(0).expand(12000, -1)

    sr_i4 = fake_quant_int_sr(rep, bits=4, dim=-1, use_sr=True).mean(dim=0)
    assert float((sr_i4 - x).abs().max().item()) < 0.01

    sr_fp8 = fake_quant_fp8_e4m3_rowwise(rep, use_sr=True).mean(dim=0)
    assert float((sr_fp8 - x).abs().max().item()) < 0.01

    sr_bf16 = stochastic_round_bf16(rep).float().mean(dim=0)
    assert float((sr_bf16 - x).abs().max().item()) < 1e-3


def test_dual_verifier_rank_fusion_demotes_single_oracle_goodhart():
    cands = [
        {"id": "consensus", "b2_iptm": 0.86, "af2_ipae": 4.2, "seq_entropy": 2.8, "has_severe_clash": False},
        {"id": "goodhart", "b2_iptm": 0.92, "af2_ipae": 19.5, "seq_entropy": 2.7, "has_severe_clash": False},
        {"id": "clashed", "b2_iptm": 0.95, "af2_ipae": 3.0, "seq_entropy": 2.9, "has_severe_clash": True},
    ]
    verifiers = [
        VerifierSpec("b2_iptm", higher_is_better=True),
        VerifierSpec("af2_ipae", higher_is_better=False),
    ]
    ranked = dual_verifier_rank_fusion(cands, verifiers)
    assert ranked[0]["id"] == "consensus"
    assert ranked[-1]["id"] == "clashed" and ranked[-1]["tts_vetoed"]


def test_sanitized_config_has_no_internal_paths():
    import re

    cfg_text = (WEIGHTS_DIR / "config.json").read_text()
    cfg = json.loads(cfg_text)
    assert cfg["model_name"] == "HyDeNovo-1.0"
    assert cfg["parameters"]["flow"] == 213784564
    assert cfg["parameters"]["bio_vavae"] == 257174161
    assert cfg["parameters"]["total"] == 470958725
    # Verify paper inference schedule (60 steps, tail_steps=16, local_latents p=1.75, tsr 4/12).
    gen = cfg["generation"]
    assert gen["args"]["nsteps"] == 60
    assert gen["model"]["bb_ca"]["schedule"]["tail_steps"] == 16
    assert gen["model"]["local_latents"]["schedule"]["p"] == 1.75
    assert gen["model"]["local_latents"]["schedule"]["tail_steps"] == 16
    assert gen["model"]["local_latents"]["simulation_step_params"]["tsr_k"] == 4.0
    assert gen["model"]["local_latents"]["simulation_step_params"]["tsr_sigma"] == 12.0
    assert not re.search(r'"/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+', cfg_text)


def test_model_wrapper_sample_and_decode_wiring():
    """HyDeNovoModel.sample_batch must call proteina.predict_step, and decode must pass z_latent."""
    from types import SimpleNamespace
    from hydenovo import HyDeNovoModel

    seen: dict[str, object] = {}

    class DummyAE(nn.Module):
        def __init__(self):
            super().__init__()
            self.w = nn.Parameter(torch.zeros(1))

        def encode(self, batch):
            seen["encode_keys"] = sorted(batch.keys())
            return {"z_latent": torch.zeros(1, 4, 32)}

        def decode(self, batch, required_atom_mask=None):
            seen["decode_z_shape"] = tuple(batch["z_latent"].shape)
            seen["decode_ca_shape"] = tuple(batch["ca_coors_nm"].shape)
            seen["decode_req_mask"] = required_atom_mask
            return {"coors_nm": torch.zeros(1, 4, 37, 3)}

    class DummyProteina(nn.Module):
        def __init__(self):
            super().__init__()
            self.nn = nn.Linear(4, 4)
            self.autoencoder = DummyAE()
            self.inf_cfg = SimpleNamespace(args=SimpleNamespace(nsteps=60))

        def predict_step(self, batch, batch_idx):
            seen["predict_step_called"] = (batch_idx, "atom_array_batch" in batch)
            return [{"example_id": "demo", "generated_atom_array": None}]

    wrapper = HyDeNovoModel(DummyProteina(), config={"generation": {}})
    out = wrapper.sample_batch({"atom_array": [None], "example_id": ["demo"]}, autocast_bf16=False)
    assert out[0]["example_id"] == "demo"
    assert seen["predict_step_called"] == (0, True)

    enc = wrapper.encode({"coords": torch.zeros(1, 4, 37, 3), "atom37_mask": torch.ones(1, 4, 37, dtype=torch.bool)})
    assert "coords_nm" in seen["encode_keys"] and "coord_mask" in seen["encode_keys"]
    wrapper.decode({"coords": torch.zeros(1, 4, 37, 3)}, enc["z_latent"], autocast_bf16=False)
    assert seen["decode_z_shape"] == (1, 4, 32)
    assert seen["decode_ca_shape"] == (1, 4, 3)
    assert seen["decode_req_mask"] is None


@pytest.mark.skipif(
    not ((WEIGHTS_DIR / "flow.safetensors").is_file() and (WEIGHTS_DIR / "bio_vavae.safetensors").is_file()),
    reason="Release safetensors weights not downloaded into weights/",
)
def test_strict_pretrained_load_cpu():
    import sys
    from hydenovo import HyDeNovoModel

    model = HyDeNovoModel.from_pretrained(WEIGHTS_DIR, device="cpu", dtype=None)
    assert "rfproteina" not in sys.modules
    assert sum(t.numel() for t in model.flow.state_dict().values()) == 213784564
    assert sum(t.numel() for t in model.autoencoder.state_dict().values()) == 257174161
    assert model.proteina.inf_cfg is not None
    if (WEIGHTS_DIR / "sitehead_v15_unified.safetensors").is_file():
        assert model.site_head is not None
        assert len(model.site_head.keys()) == 80
        assert model.site_head.verify_bit_exact(model.proteina)["max_abs_diff"] == 0.0
