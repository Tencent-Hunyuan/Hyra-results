"""Unit tests for the embedded standalone runtime and zero-loss efficiency optimizations."""
from __future__ import annotations

import sys
from pathlib import Path

import pytest
import torch

from hydenovo import (
    FusedBiGatedPairReadIn,
    HyDeNovoModel,
    decode_sequence,
    fuse_inference_weights,
    invalidate_fused_weights,
    make_ligand_binder_batch,
    make_monomer_batch,
    make_motif_batch,
    make_nucleic_binder_batch,
    make_ppi_batch,
    read_protein_structure,
    write_mmcif,
    write_pdb,
)
from hydenovo._runtime.blocks import MultiheadAttnAndTransition
from hydenovo._runtime.conditions import (
    C_CRD,
    C_CRDGRP,
    C_HOT,
    C_SEQ,
    SEQUENCE_PROBABILITY_CONDITIONS,
)
from hydenovo._runtime.norm import set_norm_type
from hydenovo._runtime.pair_bias_attn import PairBiasAttention
from hydenovo._runtime.tri_mult import TriangleMultiplicationIncoming, TriangleMultiplicationOutgoing
from hydenovo._runtime.vocab import UNIFIED_ATOM37_ENCODING, TokenType

REPO_ROOT = Path(__file__).resolve().parents[1]
WEIGHTS_DIR = REPO_ROOT / "weights"


def test_zero_copy_pair_read_in_matches_transpose_reference():
    """Zero-copy strided column bmm matches the reference contiguous transpose exactly."""
    torch.manual_seed(0)
    set_norm_type("rmsnorm_torch")
    for b in (1, 3):
        n, dp, ds, dc, h = 11, 24, 32, 16, 4
        mod = FusedBiGatedPairReadIn(dp, ds, dc, heads=h).eval()
        torch.nn.init.normal_(mod.out.weight, std=0.1)
        torch.nn.init.normal_(mod.gate.weight, std=0.1)

        z = torch.randn(b, n, n, dp)
        c = torch.randn(b, n, dc)
        mask = torch.ones(b, n, dtype=torch.bool)
        if b > 1:
            mask[1, 8:] = False

        # Reference implementation using explicit zn.transpose(1, 2).contiguous()
        zn = mod.norm(z)
        r_log, c_log = mod.attn_rc(zn).float().chunk(2, dim=-1)
        r_log = r_log.masked_fill(~mask[:, None, :, None], -1e9)
        c_log = c_log.masked_fill(~mask[:, :, None, None], -1e9)
        r_attn = torch.softmax(r_log, dim=2).to(zn.dtype)
        c_attn = torch.softmax(c_log, dim=1).to(zn.dtype)
        r_w = r_attn.permute(0, 1, 3, 2).reshape(b * n, h, n)
        row_ref = torch.bmm(r_w, zn.reshape(b * n, n, dp)).reshape(b, n, h * dp)
        c_w = c_attn.permute(0, 2, 3, 1).reshape(b * n, h, n)
        col_ref = torch.bmm(c_w, zn.transpose(1, 2).contiguous().reshape(b * n, n, dp)).reshape(b, n, h * dp)
        ref = (mod.out(torch.cat([row_ref, col_ref], dim=-1)) * (1.0 + torch.tanh(mod.gate(c)))) * mask[..., None]

        out = mod(z, c, mask)
        assert torch.allclose(out, ref, atol=1e-6), f"max diff={(out - ref).abs().max().item()}"

        # Unpadded fast path (mask=None) matches all-True mask identically
        if b == 1:
            out_unpadded = mod(z, c, None)
            assert torch.allclose(out_unpadded, out, atol=0.0)


def test_fused_projections_exactness_and_invalidation():
    """Pre-fused projections match unfused outputs and refresh cleanly on in-place weight mutation."""
    torch.manual_seed(1)
    set_norm_type("rmsnorm_torch")
    b, n, ds, dp = 2, 10, 48, 24

    # 1) PairBiasAttention QKVG fusion
    attn = PairBiasAttention(node_dim=ds, dim_head=12, heads=4, bias=True, dim_out=ds, qkln=True, pair_dim=dp).eval()
    x = torch.randn(b, n, ds)
    z = torch.randn(b, n, n, dp)
    mask = torch.ones(b, n, n, dtype=torch.bool)
    with torch.no_grad():
        ref = attn(x, z, mask)
        ref_nomask = attn(x, z, None)
        assert torch.allclose(ref, ref_nomask, atol=1e-6)

        assert fuse_inference_weights(attn) == 1
        fused = attn(x, z, None)
        assert torch.allclose(fused, ref, atol=1e-5)

        # Mutate underlying parameter in-place (as SiteHeadV15SideBranch.activate does)
        attn.to_g.weight.mul_(0.5)
        invalidate_fused_weights(attn, refresh=True)
        mutated_fused = attn(x, z, None)
        attn._fuse_projections = False
        mutated_ref = attn(x, z, None)
        assert torch.allclose(mutated_fused, mutated_ref, atol=1e-5)

    # 2) TriangleMultiplicativeUpdate Outgoing & Incoming fusion
    for cls in (TriangleMultiplicationOutgoing, TriangleMultiplicationIncoming):
        tri = cls(c_z=dp, c_hidden=16, bias=False, backend="torch").eval()
        torch.nn.init.normal_(tri.linear_z.weight, std=0.1)
        pmask = torch.ones(b, n, n, dtype=torch.float32)
        with torch.no_grad():
            ref_t = tri(z, pmask)
            ref_t_nomask = tri(z, None)
            assert torch.allclose(ref_t, ref_t_nomask, atol=0.0)

            assert fuse_inference_weights(tri) == 1
            fused_t = tri(z, None)
            assert torch.allclose(fused_t, ref_t, atol=1e-5)

            tri.linear_a_p.weight.add_(0.25)
            invalidate_fused_weights(tri, refresh=True)
            mutated_t = tri(z, None)
            tri._fuse_projections = False
            mutated_t_ref = tri(z, None)
            assert torch.allclose(mutated_t, mutated_t_ref, atol=1e-5)


def test_unpadded_fast_path_transformer_block():
    torch.manual_seed(2)
    set_norm_type("rmsnorm_torch")
    b, n, ds, dp, dc = 2, 9, 48, 24, 16
    blk = MultiheadAttnAndTransition(
        dim_token=ds,
        dim_pair=dp,
        nheads=4,
        dim_cond=dc,
        residual_mha=True,
        residual_transition=True,
        parallel_mha_transition=False,
        use_attn_pair_bias=True,
        use_qkln=True,
    ).eval()
    x = torch.randn(b, n, ds)
    z = torch.randn(b, n, n, dp)
    c = torch.randn(b, n, dc)
    mask = torch.ones(b, n, dtype=torch.bool)
    with torch.no_grad():
        y_masked = blk(x, z, c, mask)
        y_fast = blk(x, z, c, None)
    assert torch.allclose(y_masked, y_fast, atol=1e-6)


def test_structure_io_roundtrip_mmcif_and_pdb(tmp_path: Path):
    """make_monomer_batch + write_mmcif/write_pdb + read_protein_structure round-trip."""
    seq = "ACDEFGHIKLMNPQRSTVWY"
    batch = make_monomer_batch(len(seq), batch_size=1, fixed_sequence=seq)
    assert batch["padding_mask"].shape == (1, 20)
    assert batch["token_bond_path_length"][0, 0, 19].item() == 19
    assert batch["canonical_polymer_ordering"][0, 1, 0].item() == 1
    assert batch["canonical_polymer_ordering"][0, 0, 1].item() == -1

    res_ids = torch.tensor(
        [UNIFIED_ATOM37_ENCODING.token_to_idx[aa3] for aa3 in (
            "ALA", "CYS", "ASP", "GLU", "PHE", "GLY", "HIS", "ILE", "LYS", "LEU",
            "MET", "ASN", "PRO", "GLN", "ARG", "SER", "THR", "VAL", "TRP", "TYR",
        )],
        dtype=torch.long,
    )
    assert decode_sequence(res_ids) == seq

    coords = torch.zeros(20, 37, 3)
    atom_mask = torch.zeros(20, 37, dtype=torch.bool)
    for i in range(20):
        # Populate N (0), CA (1), C (2), O (4)
        for slot, dx in ((0, -1.4), (1, 0.0), (2, 1.5), (4, 2.2)):
            coords[i, slot] = torch.tensor([i * 3.8 + dx, 1.0, -0.5])
            atom_mask[i, slot] = True

    cif_path = write_mmcif(tmp_path / "test.cif", coords, res_ids, atom_mask)
    pdb_path = write_pdb(tmp_path / "test.pdb", coords, res_ids, atom_mask)
    assert cif_path.is_file() and pdb_path.is_file()

    for p in (cif_path, pdb_path):
        reloaded = read_protein_structure(p)
        assert reloaded["coords"].shape == (1, 20, 37, 3)
        assert decode_sequence(reloaded["residue_type"][0]) == seq
        assert torch.allclose(reloaded["coords"][0, :, 1, :], coords[:, 1, :], atol=1e-2)
        assert bool(reloaded["atom37_mask"][0, :, 1].all().item())


@pytest.mark.skipif(
    not ((WEIGHTS_DIR / "flow.safetensors").is_file() and (WEIGHTS_DIR / "bio_vavae.safetensors").is_file()),
    reason="Release safetensors weights not downloaded into weights/",
)
def test_embedded_static_cache_cycle0_and_e2e_cpu_smoke(tmp_path: Path):
    """Verify exact static-cache + cycle-0 parity and full standalone CPU generation + SiteHead."""
    model = HyDeNovoModel.from_pretrained(WEIGHTS_DIR, device="cpu", dtype=None, fuse_projections=True)
    assert "rfproteina" not in sys.modules
    # Cast flow to float32 on CPU for tight numerical parity checks (BF16 weights -> FP32 math).
    model.flow.float()
    invalidate_fused_weights(model.flow, refresh=True)

    torch.manual_seed(7)
    batch = make_monomer_batch(10, batch_size=1)
    batch["x_t"] = {
        "bb_ca": torch.randn(1, 10, 3),
        "local_latents": torch.randn(1, 10, 32),
    }
    batch["t"] = {
        "bb_ca": torch.tensor([0.35]),
        "local_latents": torch.tensor([0.55]),
    }
    batch["n_recycle"] = 2

    # 1) Compare uncached + unfused reference vs static-cache + fused + cycle-0 skip + unpadded fast path
    with torch.no_grad():
        # Reference: disable fusion and static cache, disable cycle-0 skip
        for m in model.flow.modules():
            if hasattr(m, "_fuse_projections"):
                m._fuse_projections = False
        orig_skip = model.flow._can_skip_cycle0_zero_state
        model.flow._can_skip_cycle0_zero_state = lambda: False  # type: ignore[method-assign]
        ref_out = model.flow(batch)

        # Optimized: re-enable fusion, cycle-0 skip, and static cache + unpadded fast path
        model.flow._can_skip_cycle0_zero_state = orig_skip  # type: ignore[method-assign]
        fuse_inference_weights(model.flow)
        with model.flow.sampling_cache_context(batch, all_valid=True):
            opt_out = model.flow(batch)

    ca_diff = float((opt_out["bb_ca"]["v"] - ref_out["bb_ca"]["v"]).abs().max().item())
    lat_diff = float((opt_out["local_latents"]["v"] - ref_out["local_latents"]["v"]).abs().max().item())
    seq_diff = float((opt_out["sequence"]["logits"] - ref_out["sequence"]["logits"]).abs().max().item())
    assert ca_diff < 1e-4, f"ca_diff={ca_diff}"
    assert lat_diff < 1e-4, f"lat_diff={lat_diff}"
    assert seq_diff < 1e-4, f"seq_diff={seq_diff}"

    # 2) Also verify static cache with padded batch (all_valid=False) & non-empty coord groups
    batch_pad = make_monomer_batch(10, batch_size=2)
    batch_pad["padding_mask"][1, 7:] = False
    batch_pad[C_CRDGRP.full_name][0, :3, 1] = 1
    batch_pad["x_t"] = {
        "bb_ca": torch.randn(2, 10, 3),
        "local_latents": torch.randn(2, 10, 32),
    }
    batch_pad["t"] = {
        "bb_ca": torch.tensor([0.4, 0.4]),
        "local_latents": torch.tensor([0.6, 0.6]),
    }
    batch_pad["n_recycle"] = 1
    with torch.no_grad():
        torch.manual_seed(99)
        ref_pad = model.flow(batch_pad)
        torch.manual_seed(99)
        with model.flow.sampling_cache_context(batch_pad, all_valid=False):
            opt_pad = model.flow(batch_pad)
    assert float((opt_pad["bb_ca"]["v"] - ref_pad["bb_ca"]["v"]).abs().max().item()) < 1e-4

    # 3) Full standalone generation smoke test (2 steps, L=10) + mmCIF export + reload + SiteHead-v1.5
    designs = model.generate_monomer(
        length=10,
        num_samples=1,
        seed=42,
        nsteps=2,
        autocast_bf16=False,
        output_dir=tmp_path,
        format="cif",
    )
    assert len(designs) == 1
    assert len(designs[0]["sequence"]) == 10
    assert Path(designs[0]["output_path"]).is_file()
    assert torch.isfinite(designs[0]["coors"]).all()

    reloaded = read_protein_structure(designs[0]["output_path"])
    fn = model.predict_function(reloaded, top_k=5, autocast_bf16=False)
    assert fn["probs"].shape == (1, 5120)
    assert fn["site_probs"].shape == (1, 10, 4)

    if model.site_head is not None:
        # Ensure SiteHead-v1.5 actually changes logits even when fuse_projections=True,
        # and leaves trunk bit-exact afterwards!
        base_sites = fn["site_probs"][0, :, :3]
        v15_logits = model.predict_sites_v15(reloaded, autocast_bf16=False)
        assert v15_logits.shape == (1, 10, 3)
        assert float((torch.sigmoid(v15_logits[0]) - base_sites).abs().max().item()) > 1e-3
        assert model.site_head.verify_bit_exact(model.proteina)["max_abs_diff"] == 0.0


def _write_synthetic_multimodal_pdb(path: Path) -> Path:
    """Write a synthetic PDB with protein chain A (6 res), DNA chain C (3 nt), and HETATM ligand ATP."""
    lines = []
    serial = 1
    # Protein chain A: residues 10..15 shifted far from origin (+100, -50, +25)
    aas = ["ALA", "GLY", "SER", "VAL", "LEU", "ASP"]
    for idx, res in enumerate(aas):
        rseq = 10 + idx
        bx = 100.0 + idx * 3.8
        for aname, dx, dy, dz, elem in (
            ("N", -1.2, 0.0, 0.0, "N"),
            ("CA", 0.0, 0.0, 0.0, "C"),
            ("C", 1.4, 0.0, 0.0, "C"),
            ("O", 2.0, 1.1, 0.0, "O"),
            ("CB", 0.0, -1.5, 0.2, "C"),
        ):
            if res == "GLY" and aname == "CB":
                continue
            af = f" {aname:<3s}"
            lines.append(
                f"ATOM  {serial:5d} {af} {res:>3s} A{rseq:4d}    "
                f"{bx + dx:8.3f}{-50.0 + dy:8.3f}{25.0 + dz:8.3f}  1.00  0.00          {elem:>2s}"
            )
            serial += 1

    # DNA chain C: residues 1..3
    for idx, res in enumerate(("DA", "DC", "DG")):
        rseq = 1 + idx
        bx = 110.0 + idx * 5.0
        for aname, dx, dy, dz, elem in (
            ("P", -2.0, 0.0, 0.0, "P"),
            ("C1'", 0.0, 0.0, 0.0, "C"),
            ("C2'", 1.2, 0.4, 0.0, "C"),
            ("C3'", 1.5, -0.8, 0.0, "C"),
        ):
            af = f" {aname:<3s}"
            lines.append(
                f"ATOM  {serial:5d} {af} {res:>3s} C{rseq:4d}    "
                f"{bx + dx:8.3f}{-40.0 + dy:8.3f}{20.0 + dz:8.3f}  1.00  0.00          {elem:>2s}"
            )
            serial += 1

    # HETATM ligand LIG on chain L (4 heavy atoms in a chain/ring with CONECT)
    lig_serials = []
    for idx, (aname, x, y, z, elem) in enumerate(
        (
            ("C1", 95.0, -52.0, 22.0, "C"),
            ("C2", 96.4, -52.0, 22.0, "C"),
            ("N1", 97.1, -50.8, 22.0, "N"),
            ("O1", 95.0, -53.2, 22.0, "O"),
        )
    ):
        lig_serials.append(serial)
        af = f" {aname:<3s}"
        lines.append(
            f"HETATM{serial:5d} {af} LIG L 201    {x:8.3f}{y:8.3f}{z:8.3f}  1.00  0.00          {elem:>2s}"
        )
        serial += 1
    # Bonds: C1-C2 (single), C2-N1 (single), C1=O1 (double via duplicate CONECT)
    s0, s1, s2, s3 = lig_serials
    lines.append(f"CONECT{s0:5d}{s1:5d}{s3:5d}{s3:5d}")
    lines.append(f"CONECT{s1:5d}{s2:5d}")
    lines.append("END")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


def test_multimodal_batch_builders_and_conditioning_invariants(tmp_path: Path):
    """Verify exact conditioning schema for monomer fixed_seq, PPI, motif, ligand, and nucleic batches."""
    pdb_path = _write_synthetic_multimodal_pdb(tmp_path / "complex.pdb")

    # 1) Fixed-sequence monomer populates BOTH C_SEQ and the 28 sequence-probability channels
    mb = make_monomer_batch(4, batch_size=2, fixed_sequence="AXGX")
    ala_cond = next(c for c in SEQUENCE_PROBABILITY_CONDITIONS if c.token_name == "ALA")
    gly_cond = next(c for c in SEQUENCE_PROBABILITY_CONDITIONS if c.token_name == "GLY")
    assert mb[ala_cond.full_name][0, 0].item() == 1.0
    assert mb[gly_cond.full_name][0, 0].item() == 0.0
    assert mb[gly_cond.full_name][0, 2].item() == 1.0
    assert torch.isnan(mb[ala_cond.full_name][0, 1]).item()
    assert torch.isnan(mb[ala_cond.full_name][0, 3]).item()

    # 2) PPI binder (all-atom + hotspot + backbone-only)
    ppi = make_ppi_batch(pdb_path, binder_length=5, target_chains="A", hotspots=["A11", "A14"], batch_size=2)
    assert ppi["padding_mask"].shape == (2, 11)
    assert not bool(ppi["coord_cond_mask"][0, :5].any().item())
    assert bool(ppi["coord_cond_mask"][0, 5:].all().item())
    # Centered on target coordinates (mean of conditioned atoms == 0)
    crd_fin = torch.isfinite(ppi[C_CRD.full_name][0]).all(dim=-1)
    assert float(ppi[C_CRD.full_name][0][crd_fin].mean(dim=0).abs().max().item()) < 1e-4
    # Hotspots applied on residue 11 (offset 1 -> tok 6) and 14 (offset 4 -> tok 9)
    assert bool(ppi[C_HOT.full_name][0, 6, 1].item())
    assert bool(ppi[C_HOT.full_name][0, 9, 1].item())
    assert not bool(ppi[C_HOT.full_name][0, 5, 1].item())
    # Sequence probability channels populated for target, NaN for binder
    assert torch.isnan(ppi[ala_cond.full_name][0, :5]).all().item()
    assert ppi[ala_cond.full_name][0, 5].item() == 1.0
    # Cross-chain topology is disconnected
    assert ppi["token_bond_path_length"][0, 0, 5].item() == 0
    assert ppi["token_bond_path_length"][0, 5, 10].item() == 5

    ppi_bb = make_ppi_batch(pdb_path, binder_length=5, target_chains="A", backbone_only=True)
    # CB (slot 3) on ALA (tok 5) must NOT be coordinate-conditioned in backbone_only mode
    assert torch.isfinite(ppi_bb[C_CRD.full_name][0, 5, 1]).all().item()
    assert torch.isnan(ppi_bb[C_CRD.full_name][0, 5, 3]).all().item()
    assert ppi_bb[C_CRDGRP.full_name][0, 5, 3].item() == C_CRDGRP.UNKNOWN_COORDS

    # 3) Motif scaffolding (string contig and tuple list agree)
    m_str = make_motif_batch(pdb_path, "3/A11-13/4", batch_size=1)
    m_tup = make_motif_batch(pdb_path, [("generate", 3), ("motif", "A", 11, 13), ("generate", 4)], batch_size=1)
    assert m_str["padding_mask"].shape == (1, 10)
    assert torch.equal(m_str["coord_cond_mask"], m_tup["coord_cond_mask"])
    assert not bool(m_str["coord_cond_mask"][0, :3].any().item())
    assert bool(m_str["coord_cond_mask"][0, 3:6].all().item())
    assert not bool(m_str["coord_cond_mask"][0, 6:].any().item())
    assert m_str["token_bond_path_length"][0, 0, 9].item() == 9

    # 4) Small-molecule ligand binder (atomized tokens, bond order, BFS path lengths, zero seq-prob)
    lig = make_ligand_binder_batch(pdb_path, binder_length=6, ligand_resname="LIG", batch_size=1)
    assert lig["padding_mask"].shape == (1, 10)  # 6 binder + 4 heavy atoms
    assert bool(lig["supports_local_latent"][0, :6].all().item())
    assert not bool(lig["supports_local_latent"][0, 6:].any().item())
    assert bool((lig["token_type"][0, 6:] == TokenType.ATOMIZED).all().item())
    assert lig["element"][0, 6, 1].item() == 6  # C
    assert lig["element"][0, 8, 1].item() == 7  # N
    assert lig["element"][0, 9, 1].item() == 8  # O
    assert bool(lig["bond_mask"][0, 6, 7].item())
    assert lig["bond_order"][0, 6, 9].item() == 2  # C1=O1 double bond
    assert lig["token_bond_path_length"][0, 8, 9].item() == 3  # N1-C2-C1-O1 = 3 hops
    # Atomized tokens have 0.0 across all 28 sequence probability channels (not NaN)
    assert lig[ala_cond.full_name][0, 6].item() == 0.0

    # Write protein + HETATM ligand mmCIF & PDB via export_meta
    coords_dummy = lig["coords"][0].clone()
    coords_dummy[:6, 1, :] = torch.arange(6, dtype=torch.float32)[:, None]
    res_dummy = lig["residue_type"][0].clone()
    res_dummy[:6] = UNIFIED_ATOM37_ENCODING.token_to_idx["ALA"]
    res_dummy[6:] = -1
    amask_dummy = lig["atom37_mask"][0].clone()
    amask_dummy[:6, 1] = True
    cif_p = write_mmcif(tmp_path / "lig_out.cif", coords_dummy, res_dummy, amask_dummy, export_meta=lig["_export_meta"])
    pdb_p = write_pdb(tmp_path / "lig_out.pdb", coords_dummy, res_dummy, amask_dummy, export_meta=lig["_export_meta"])
    assert "HETATM" in cif_p.read_text() and "LIG" in cif_p.read_text()
    assert "HETATM" in pdb_p.read_text() and "LIG" in pdb_p.read_text()

    # 5) Nucleic-acid binder (DNA C1' at slot 1)
    na = make_nucleic_binder_batch(pdb_path, binder_length=5, target_chains="C", hotspots=["C2"])
    assert na["padding_mask"].shape == (1, 8)  # 5 binder + 3 DNA
    assert bool((na["token_type"][0, 5:] == TokenType.DNA).all().item())
    assert bool(na["supports_local_latent"][0].all().item())
    assert bool(na["coord_cond_mask"][0, 5:].all().item())
    assert bool(na[C_HOT.full_name][0, 6, 1].item())
    da_cond = next(c for c in SEQUENCE_PROBABILITY_CONDITIONS if c.token_name == "DA")
    assert na[da_cond.full_name][0, 5].item() == 1.0


def test_cli_help_and_metadata_commands(capsys):
    """Verify CLI parser and zero-GPU commands (info, vocab)."""
    from hydenovo.__main__ import main

    assert main(["info", "--weights", str(WEIGHTS_DIR)]) == 0
    info_out = capsys.readouterr().out
    assert "HyDeNovo-1.0" in info_out

    assert main(["vocab", "GO:0005524", "--weights", str(WEIGHTS_DIR)]) == 0
    vocab_out = capsys.readouterr().out
    assert "GO:0005524" in vocab_out


@pytest.mark.skipif(
    not ((WEIGHTS_DIR / "flow.safetensors").is_file() and (WEIGHTS_DIR / "bio_vavae.safetensors").is_file()),
    reason="Release safetensors weights not downloaded into weights/",
)
def test_multimodal_e2e_cpu_smoke(tmp_path: Path):
    """End-to-end 2-step CPU smoke test for PPI, motif, ligand, nucleic, inverse_fold, and partial_diffuse."""
    pdb_path = _write_synthetic_multimodal_pdb(tmp_path / "target.pdb")
    model = HyDeNovoModel.from_pretrained(WEIGHTS_DIR, device="cpu", dtype=None, fuse_projections=True)
    model.flow.float()
    invalidate_fused_weights(model.flow, refresh=True)

    # 1) PPI binder
    ppi_res = model.generate_ppi_binder(
        pdb_path, binder_length=4, target_chains="A", hotspots=["A11"], seed=1, nsteps=2, autocast_bf16=False, output_dir=tmp_path / "ppi"
    )
    assert len(ppi_res[0]["binder_sequence"]) == 4
    assert Path(ppi_res[0]["output_path"]).is_file()
    # Output frame restored near input target coordinates (~100, -50, 25)
    assert float(ppi_res[0]["coors"][4:, 1, 0].mean().item()) > 80.0

    # 2) Motif scaffold
    motif_res = model.generate_motif_scaffold(
        pdb_path, segments="2/A11-13/2", seed=2, nsteps=2, autocast_bf16=False, output_dir=tmp_path / "motif"
    )
    assert len(motif_res[0]["sequence"]) == 7
    assert Path(motif_res[0]["output_path"]).is_file()

    # 3) Small-molecule ligand binder (writes HETATM LIG)
    lig_res = model.generate_ligand_binder(
        pdb_path, binder_length=4, ligand_resname="LIG", seed=3, nsteps=2, autocast_bf16=False, output_dir=tmp_path / "lig"
    )
    assert len(lig_res[0]["binder_sequence"]) == 4
    lig_cif = Path(lig_res[0]["output_path"]).read_text()
    assert "HETATM" in lig_cif and "LIG" in lig_cif

    # 4) DNA binder
    na_res = model.generate_nucleic_binder(
        pdb_path, binder_length=4, target_chains="C", seed=4, nsteps=2, autocast_bf16=False, output_dir=tmp_path / "na"
    )
    assert len(na_res[0]["binder_sequence"]) == 4
    assert Path(na_res[0]["output_path"]).is_file()

    # 5) Inverse folding
    if_res = model.inverse_fold(
        pdb_path, chains="A", seed=5, nsteps=2, autocast_bf16=False, output_dir=tmp_path / "invfold"
    )
    assert len(if_res[0]["sequence"]) == 6
    assert Path(if_res[0]["output_path"]).is_file()

    # 6) Partial diffusion
    pd_res = model.partial_diffuse(
        pdb_path, chains="A", partial_fraction=0.5, seed=6, nsteps=4, autocast_bf16=False, output_dir=tmp_path / "partial"
    )
    assert len(pd_res[0]["sequence"]) == 6
    assert Path(pd_res[0]["output_path"]).is_file()
