"""Command-line entry point for HyDeNovo-1.0."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from . import __version__
from ._runtime.structure_io import write_mmcif, write_pdb
from .function import FunctionVocabulary, SITE_CHANNEL_NAMES
from .model import HyDeNovoModel
from .ranking import VerifierSpec, dual_verifier_rank_fusion


def _load_model_from_args(args: argparse.Namespace) -> tuple[HyDeNovoModel, str, float]:
    import time
    import torch

    device = args.device or ("cuda" if torch.cuda.is_available() else "cpu")
    t0 = time.perf_counter()
    model = HyDeNovoModel.from_pretrained(
        args.weights,
        device=device,
        dtype=torch.bfloat16 if device.startswith("cuda") else None,
        compile=bool(getattr(args, "compile", False)),
        ae_decoder_int8=bool(getattr(args, "ae_decoder_int8", False)),
    )
    return model, device, time.perf_counter() - t0


def _write_cli_designs(
    designs: list[dict],
    out_arg: str,
    fmt: str,
) -> list[str]:
    out_paths: list[str] = []
    out_target = Path(out_arg)
    for i, item in enumerate(designs):
        if len(designs) == 1 and out_target.suffix.lower() in (".cif", ".pdb"):
            p = out_target
        else:
            ext = "pdb" if fmt.lower() == "pdb" else "cif"
            p = out_target / f"{item.get('example_id', f'design_{i}')}.{ext}"
        writer = write_pdb if p.suffix.lower() == ".pdb" else write_mmcif
        writer(
            p,
            item["coors"],
            item["residue_type"],
            item["atom_mask"],
            padding_mask=item["padding_mask"],
            export_meta=item.get("export_meta"),
        )
        out_paths.append(str(p))
    return out_paths


def _cmd_info(args: argparse.Namespace) -> int:
    wdir = Path(args.weights)
    cfg_path = wdir / "config.json"
    if not cfg_path.is_file():
        raise FileNotFoundError(f"Could not find {cfg_path}")
    cfg = json.loads(cfg_path.read_text())
    summary = {
        "package_version": __version__,
        "model_name": cfg.get("model_name"),
        "architecture": cfg.get("architecture"),
        "parameters": cfg.get("parameters"),
        "vocab_size": cfg.get("vocab_size"),
        "site_channels": cfg.get("site_channels"),
        "weights_present": {
            k: (wdir / v).is_file() for k, v in cfg.get("weights", {}).items()
        },
    }
    print(json.dumps(summary, indent=2))
    return 0


def _cmd_vocab(args: argparse.Namespace) -> int:
    vocab = FunctionVocabulary.from_file(Path(args.weights) / "func_vocab.json")
    query = args.query.strip().upper()
    matches = [t for t in vocab.vocab if query in t.upper()]
    print(json.dumps({"query": args.query, "count": len(matches), "matches": matches[: args.limit]}, indent=2))
    return 0


def _cmd_rank(args: argparse.Namespace) -> int:
    candidates = json.loads(Path(args.input).read_text())
    verifiers: list[VerifierSpec] = []
    for raw in args.verifier:
        parts = raw.split(":")
        name = parts[0]
        direction = parts[1].lower() if len(parts) > 1 else "max"
        weight = float(parts[2]) if len(parts) > 2 else 1.0
        verifiers.append(VerifierSpec(name=name, higher_is_better=(direction != "min"), weight=weight))
    ranked = dual_verifier_rank_fusion(
        candidates,
        verifiers,
        rrf_k=args.rrf_k,
        disagreement_penalty=args.disagreement_penalty,
    )
    out = json.dumps(ranked, indent=2)
    if args.out:
        Path(args.out).write_text(out + "\n")
    else:
        print(out)
    return 0


def _cmd_bench(args: argparse.Namespace) -> int:
    """Benchmark the INT8 W8A8 decoder against BF16 and the fake-quant reference."""
    import torch
    import torch.nn as nn

    from .fast_int8 import FastInt8W8A8Linear, TRITON_AVAILABLE
    from .quantization import fake_quant_int_sr

    if not torch.cuda.is_available():
        raise SystemExit("bench requires a CUDA device")
    if not TRITON_AVAILABLE:
        raise SystemExit("bench requires Triton (install the Linux PyTorch wheel)")

    torch.backends.cuda.matmul.allow_tf32 = True
    rows = []
    for length, batch in args.shapes:
        K, N = args.in_features, args.out_features
        lin = nn.Linear(K, N, bias=True, device="cuda", dtype=torch.bfloat16)
        x = torch.randn(batch * length, K, device="cuda", dtype=torch.bfloat16) * 2.0

        def fake_w8a8(inp: torch.Tensor) -> torch.Tensor:
            return torch.nn.functional.linear(
                fake_quant_int_sr(inp, bits=8, dim=-1, use_sr=False),
                fake_quant_int_sr(lin.weight, bits=8, dim=-1, use_sr=False),
                lin.bias,
            )

        fast = FastInt8W8A8Linear(lin).cuda()

        def timeit(fn, iters: int) -> float:
            for _ in range(5):
                fn()
            torch.cuda.synchronize()
            start, end = torch.cuda.Event(True), torch.cuda.Event(True)
            start.record()
            for _ in range(iters):
                fn()
            end.record()
            torch.cuda.synchronize()
            return float(start.elapsed_time(end)) / iters

        iters = args.iters
        t_bf16 = timeit(lambda: torch.nn.functional.linear(x, lin.weight, lin.bias), iters)
        t_fake = timeit(lambda: fake_w8a8(x), iters)
        t_fast = timeit(lambda: fast(x), iters)

        y_bf16 = torch.nn.functional.linear(x, lin.weight, lin.bias).float()
        y_fake = fake_w8a8(x).float()
        y_fast = fast(x).float()
        rows.append(
            {
                "rows": batch * length,
                "in_features": K,
                "out_features": N,
                "bf16_ms": round(t_bf16, 4),
                "fake_w8a8_ms": round(t_fake, 4),
                "fast_int8_ms": round(t_fast, 4),
                "fast_vs_fake_speedup": round(t_fake / t_fast, 3),
                "fast_vs_bf16_ratio": round(t_fast / t_bf16, 3),
                "rel_err_fast_vs_fake": round(float((y_fast - y_fake).norm() / (y_fake.norm() + 1e-8)), 6),
                "rel_err_fast_vs_bf16": round(float((y_fast - y_bf16).norm() / (y_bf16.norm() + 1e-8)), 6),
            }
        )

    out = {
        "device": torch.cuda.get_device_name(0),
        "torch": torch.__version__,
        "note": "Isolated nn.Linear microbenchmark, not the full decoder; see docs/EFFICIENCY.md.",
        "rows": rows,
    }
    text = json.dumps(out, indent=2)
    if args.out:
        Path(args.out).write_text(text + "\n")
        print(f"wrote {args.out}")
    else:
        print(text)
    return 0


def _cmd_generate(args: argparse.Namespace) -> int:
    """Generate de novo monomers, PPI/ligand/nucleic binders, or motif scaffolds."""
    import time

    model, device, t_load = _load_model_from_args(args)
    t1 = time.perf_counter()
    common = dict(
        num_samples=args.num_samples,
        seed=args.seed,
        func_terms=args.func_term,
        cfg_scale=args.cfg_scale,
        nsteps=args.nsteps,
    )
    chains = [c.strip() for c in args.target_chains.split(",") if c.strip()] if args.target_chains else None
    hotspots = [h.strip() for h in args.hotspots.split(",") if h.strip()] if args.hotspots else None

    if args.task == "monomer":
        designs = model.generate_monomer(length=args.length, fixed_sequence=args.fixed_sequence, **common)
    elif args.task == "ppi":
        if not args.target:
            raise SystemExit("--target PDB/mmCIF is required for --task ppi")
        designs = model.generate_ppi_binder(
            args.target,
            binder_length=args.length,
            target_chains=chains,
            hotspots=hotspots,
            backbone_only=args.backbone_only,
            **common,
        )
    elif args.task == "motif":
        if not args.target or not args.segments:
            raise SystemExit("--target and --segments (e.g. '30/A15-29/30') are required for --task motif")
        designs = model.generate_motif_scaffold(
            args.target,
            segments=args.segments,
            backbone_only=args.backbone_only,
            **common,
        )
    elif args.task == "ligand":
        if not args.target:
            raise SystemExit("--target PDB/mmCIF is required for --task ligand")
        designs = model.generate_ligand_binder(
            args.target,
            binder_length=args.length,
            ligand_resname=args.ligand_resname,
            ligand_chain=args.ligand_chain,
            keep_protein_chains=chains,
            hotspots=hotspots,
            **common,
        )
    elif args.task == "nucleic":
        if not args.target:
            raise SystemExit("--target PDB/mmCIF is required for --task nucleic")
        designs = model.generate_nucleic_binder(
            args.target,
            binder_length=args.length,
            target_chains=chains,
            hotspots=hotspots,
            backbone_only=args.backbone_only,
            **common,
        )
    else:  # pragma: no cover
        raise SystemExit(f"Unsupported task: {args.task}")

    t_gen = time.perf_counter() - t1
    out_paths = _write_cli_designs(designs, args.out, args.format)
    print(
        json.dumps(
            {
                "task": args.task,
                "device": device,
                "num_samples": args.num_samples,
                "load_s": round(t_load, 3),
                "generate_s": round(t_gen, 3),
                "outputs": out_paths,
                "sequences": [d.get("binder_sequence", d["sequence"]) for d in designs],
            },
            indent=2,
        )
    )
    return 0


def _cmd_inverse_fold(args: argparse.Namespace) -> int:
    import time

    model, device, t_load = _load_model_from_args(args)
    chains = [c.strip() for c in args.chains.split(",") if c.strip()] if args.chains else None
    t1 = time.perf_counter()
    designs = model.inverse_fold(
        args.input,
        num_samples=args.num_samples,
        chains=chains,
        fixed_sequence=args.fixed_sequence,
        seed=args.seed,
        func_terms=args.func_term,
        cfg_scale=args.cfg_scale,
        nsteps=args.nsteps,
    )
    t_gen = time.perf_counter() - t1
    out_paths = _write_cli_designs(designs, args.out, args.format)
    print(
        json.dumps(
            {
                "device": device,
                "input": args.input,
                "num_samples": args.num_samples,
                "load_s": round(t_load, 3),
                "generate_s": round(t_gen, 3),
                "outputs": out_paths,
                "sequences": [d["sequence"] for d in designs],
            },
            indent=2,
        )
    )
    return 0


def _cmd_partial_diffuse(args: argparse.Namespace) -> int:
    import time

    model, device, t_load = _load_model_from_args(args)
    chains = [c.strip() for c in args.chains.split(",") if c.strip()] if args.chains else None
    t1 = time.perf_counter()
    designs = model.partial_diffuse(
        args.input,
        num_samples=args.num_samples,
        partial_fraction=args.partial_fraction,
        partial_t_backbone=args.partial_t_backbone,
        partial_t_latent=args.partial_t_latent,
        chains=chains,
        fixed_sequence=args.fixed_sequence,
        seed=args.seed,
        func_terms=args.func_term,
        cfg_scale=args.cfg_scale,
        nsteps=args.nsteps,
    )
    t_gen = time.perf_counter() - t1
    out_paths = _write_cli_designs(designs, args.out, args.format)
    print(
        json.dumps(
            {
                "device": device,
                "input": args.input,
                "num_samples": args.num_samples,
                "load_s": round(t_load, 3),
                "generate_s": round(t_gen, 3),
                "outputs": out_paths,
                "sequences": [d["sequence"] for d in designs],
            },
            indent=2,
        )
    )
    return 0


def _cmd_predict_func(args: argparse.Namespace) -> int:
    model, device, t_load = _load_model_from_args(args)
    chains = [c.strip() for c in args.chains.split(",") if c.strip()] if args.chains else None
    out = model.predict_function(args.input, chains=chains, top_k=args.top_k)
    site_probs = out["site_probs"][0].detach().cpu() if out.get("site_probs") is not None else None
    payload = {
        "device": device,
        "input": args.input,
        "load_s": round(t_load, 3),
        "top_terms": out.get("top_terms", [[]])[0],
        "site_channels": list(SITE_CHANNEL_NAMES),
        "site_max_probs": (
            {ch: round(float(site_probs[:, i].max().item()), 4) for i, ch in enumerate(SITE_CHANNEL_NAMES)}
            if site_probs is not None
            else None
        ),
    }
    text = json.dumps(payload, indent=2)
    if args.out:
        Path(args.out).write_text(text + "\n")
    else:
        print(text)
    return 0


def _cmd_predict_sites(args: argparse.Namespace) -> int:
    import torch

    model, device, t_load = _load_model_from_args(args)
    chains = [c.strip() for c in args.chains.split(",") if c.strip()] if args.chains else None
    logits = model.predict_sites_v15(args.input, chains=chains)
    probs = torch.sigmoid(logits[0]).detach().cpu()
    channels = list(SITE_CHANNEL_NAMES[:3])
    top_residues = {}
    for ci, ch in enumerate(channels):
        k = min(args.top_k, probs.shape[0])
        vals, idxs = probs[:, ci].topk(k)
        top_residues[ch] = [
            {"token_index": int(idx), "prob": round(float(val), 4)}
            for val, idx in zip(vals.tolist(), idxs.tolist())
        ]
    payload = {
        "device": device,
        "input": args.input,
        "load_s": round(t_load, 3),
        "channels": channels,
        "n_residues": int(probs.shape[0]),
        "top_residues": top_residues,
    }
    text = json.dumps(payload, indent=2)
    if args.out:
        Path(args.out).write_text(text + "\n")
    else:
        print(text)
    return 0


def _add_common_runtime_args(p: argparse.ArgumentParser) -> None:
    p.add_argument("--weights", default="weights", help="Path to weights directory")
    p.add_argument("--device", default=None, help="cuda or cpu (default: auto)")
    p.add_argument("--compile", action="store_true", help="Enable torch.compile on trunk & decoder")
    p.add_argument("--ae-decoder-int8", action="store_true", help="Enable Hopper INT8 W8A8 decoder")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="python -m hydenovo", description="HyDeNovo-1.0 CLI")
    sub = ap.add_subparsers(dest="command", required=True)

    p_info = sub.add_parser("info", help="Show model specification and local weight status")
    p_info.add_argument("--weights", default="weights")
    p_info.set_defaults(func=_cmd_info)

    p_vocab = sub.add_parser("vocab", help="Search the 5,120-class GO / EC / InterPro vocabulary")
    p_vocab.add_argument("query", help="Substring such as GO:0005524, EC:2.7, or IPR")
    p_vocab.add_argument("--weights", default="weights")
    p_vocab.add_argument("--limit", type=int, default=20)
    p_vocab.set_defaults(func=_cmd_vocab)

    p_gen = sub.add_parser(
        "generate",
        help="Generate de novo monomers, PPI / ligand / nucleic binders, or motif scaffolds",
    )
    p_gen.add_argument(
        "--task",
        choices=["monomer", "ppi", "motif", "ligand", "nucleic"],
        default="monomer",
        help="Design scenario (default: monomer)",
    )
    p_gen.add_argument("--length", type=int, default=150, help="Monomer or binder length L")
    p_gen.add_argument("--target", default=None, help="Target PDB/mmCIF for ppi, motif, ligand, or nucleic tasks")
    p_gen.add_argument("--target-chains", default=None, help="Comma-separated target chain IDs (e.g. A or A,B)")
    p_gen.add_argument("--hotspots", default=None, help="Comma-separated hotspot residues (e.g. A45,A52,A56)")
    p_gen.add_argument("--segments", default=None, help="Motif contig string (e.g. 30/A15-29/30) for --task motif")
    p_gen.add_argument("--ligand-resname", default=None, help="HETATM ligand 3-letter code for --task ligand")
    p_gen.add_argument("--ligand-chain", default=None, help="Ligand chain ID for --task ligand")
    p_gen.add_argument("--backbone-only", action="store_true", help="Condition target backbone atoms only")
    p_gen.add_argument("--fixed-sequence", default=None, help="Optional 1-letter sequence constraint for monomer")
    p_gen.add_argument("--num-samples", type=int, default=1, help="Batch size B")
    p_gen.add_argument("--out", default="hydenovo_out", help="Output .cif/.pdb file (if B=1) or directory")
    p_gen.add_argument("--format", choices=["cif", "pdb"], default="cif")
    p_gen.add_argument("--seed", type=int, default=42)
    p_gen.add_argument("--nsteps", type=int, default=None, help="Override sampling steps (default: 60)")
    p_gen.add_argument("--func-term", action="append", default=None, help="Optional GO/EC/IPR term for CFG")
    p_gen.add_argument("--cfg-scale", type=float, default=1.5)
    _add_common_runtime_args(p_gen)
    p_gen.set_defaults(func=_cmd_generate)

    p_if = sub.add_parser("inverse-fold", help="Fixed-backbone sequence and sidechain design")
    p_if.add_argument("--input", required=True, help="Input PDB or mmCIF structure")
    p_if.add_argument("--chains", default=None, help="Optional comma-separated chain filter")
    p_if.add_argument("--fixed-sequence", default=None, help="Optional 1-letter sequence mask (X for redesign)")
    p_if.add_argument("--num-samples", type=int, default=1)
    p_if.add_argument("--out", default="hydenovo_invfold")
    p_if.add_argument("--format", choices=["cif", "pdb"], default="cif")
    p_if.add_argument("--seed", type=int, default=42)
    p_if.add_argument("--nsteps", type=int, default=None)
    p_if.add_argument("--func-term", action="append", default=None)
    p_if.add_argument("--cfg-scale", type=float, default=1.5)
    _add_common_runtime_args(p_if)
    p_if.set_defaults(func=_cmd_inverse_fold)

    p_pd = sub.add_parser("partial-diffuse", help="Partial-diffusion refinement / diversification")
    p_pd.add_argument("--input", required=True, help="Input PDB or mmCIF structure")
    p_pd.add_argument("--chains", default=None, help="Optional comma-separated chain filter")
    p_pd.add_argument("--partial-fraction", type=float, default=None, help="Fraction of trajectory to denoise (e.g. 0.5)")
    p_pd.add_argument("--partial-t-backbone", type=float, default=None, help="Starting backbone time in [0, 1)")
    p_pd.add_argument("--partial-t-latent", type=float, default=None, help="Starting latent time in [0, 1)")
    p_pd.add_argument("--fixed-sequence", default=None, help="Optional 1-letter sequence mask")
    p_pd.add_argument("--num-samples", type=int, default=1)
    p_pd.add_argument("--out", default="hydenovo_partial")
    p_pd.add_argument("--format", choices=["cif", "pdb"], default="cif")
    p_pd.add_argument("--seed", type=int, default=42)
    p_pd.add_argument("--nsteps", type=int, default=None)
    p_pd.add_argument("--func-term", action="append", default=None)
    p_pd.add_argument("--cfg-scale", type=float, default=1.5)
    _add_common_runtime_args(p_pd)
    p_pd.set_defaults(func=_cmd_partial_diffuse)

    p_pf = sub.add_parser("predict-func", help="Zero-shot GO / EC / InterPro and 4-channel site prediction")
    p_pf.add_argument("--input", required=True, help="Input PDB or mmCIF structure")
    p_pf.add_argument("--chains", default=None)
    p_pf.add_argument("--top-k", type=int, default=20)
    p_pf.add_argument("--out", default=None, help="Optional output JSON path")
    _add_common_runtime_args(p_pf)
    p_pf.set_defaults(func=_cmd_predict_func)

    p_ps = sub.add_parser("predict-sites", help="Apo/holo binding-site localization via SiteHead-v1.5")
    p_ps.add_argument("--input", required=True, help="Input PDB or mmCIF structure")
    p_ps.add_argument("--chains", default=None)
    p_ps.add_argument("--top-k", type=int, default=15, help="Top residues per channel")
    p_ps.add_argument("--out", default=None, help="Optional output JSON path")
    _add_common_runtime_args(p_ps)
    p_ps.set_defaults(func=_cmd_predict_sites)

    p_rank = sub.add_parser("rank", help="Rank candidates with multi-verifier Reciprocal Rank Fusion")
    p_rank.add_argument("--input", required=True, help="JSON list of candidate metric dicts")
    p_rank.add_argument(
        "--verifier",
        action="append",
        required=True,
        help="Verifier spec as NAME[:max|min[:WEIGHT]] (repeat per verifier)",
    )
    p_rank.add_argument("--rrf-k", type=float, default=10.0)
    p_rank.add_argument("--disagreement-penalty", type=float, default=0.25)
    p_rank.add_argument("--out", default=None)
    p_rank.set_defaults(func=_cmd_rank)

    p_bench = sub.add_parser("bench", help="Benchmark the INT8 W8A8 decoder kernel against BF16")
    p_bench.add_argument(
        "--shape",
        action="append",
        default=None,
        metavar="LENxBS",
        help="Row-count probe as LENxBS (default: 100x4, 400x4, 1000x2)",
    )
    p_bench.add_argument("--in-features", type=int, default=768)
    p_bench.add_argument("--out-features", type=int, default=3072)
    p_bench.add_argument("--iters", type=int, default=50)
    p_bench.add_argument("--out", default=None)
    p_bench.set_defaults(func=_cmd_bench)

    args = ap.parse_args(argv)
    if getattr(args, "shape", None):
        parsed = []
        for spec in args.shape:
            left, _, right = spec.partition("x")
            parsed.append((int(left), int(right or 1)))
        args.shapes = parsed
    elif getattr(args, "func", None) is _cmd_bench:
        args.shapes = [(100, 4), (400, 4), (1000, 2)]
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())
