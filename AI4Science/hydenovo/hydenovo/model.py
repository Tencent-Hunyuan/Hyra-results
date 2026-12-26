"""High-level HyDeNovo-1.0 loader and standalone inference interface."""
from __future__ import annotations

import copy
import importlib.util
import itertools
import json
from pathlib import Path
from typing import Any, Sequence

import torch
from safetensors.torch import load_file

from ._runtime.blocks import fuse_inference_weights
from ._runtime.conditions import C_SEQ, SEQUENCE_PROBABILITY_CONDITIONS
from ._runtime.engine import HyDeNovoEngine
from ._runtime.structure_io import (
    _apply_sequence_conditioning,
    decode_sequence,
    make_ligand_binder_batch,
    make_monomer_batch,
    make_motif_batch,
    make_nucleic_binder_batch,
    make_ppi_batch,
    read_protein_structure,
    write_mmcif,
    write_pdb,
)
from ._runtime.vocab import AA3_TO_1, STANDARD_AA, UNIFIED_ATOM37_ENCODING
from .architecture import build_hydenovo_transformer_class
from .fast_int8 import apply_fast_int8_w8a8_decoder, int8_weight_bytes
from .function import FunctionVocabulary, function_cfg_context, predict_function as _predict_function
from .quantization import apply_ptq_or_qat


def _move_batch(batch: dict[str, Any], device: torch.device) -> dict[str, Any]:
    return {
        k: (
            v.to(device, non_blocking=(device.type == "cuda"))
            if (torch.is_tensor(v) and not k.startswith("_"))
            else v
        )
        for k, v in batch.items()
    }


def _normalize_ae_batch(batch: dict[str, Any], device: torch.device) -> dict[str, Any]:
    inp = _move_batch(batch, device)
    if "coords_nm" not in inp and "coords" in inp:
        inp["coords_nm"] = inp["coords"] / 10.0
    if "coord_mask" not in inp and "atom37_mask" in inp:
        inp["coord_mask"] = inp["atom37_mask"]
    return inp


def _cueq_ops_available() -> bool:
    if importlib.util.find_spec("cuequivariance_ops_torch") is None:
        return False
    try:
        import cuequivariance_ops_torch

        return getattr(cuequivariance_ops_torch, "IMPORT_EXCEPTION", None) is None
    except Exception:
        return False


def _set_seed(seed: int | None) -> None:
    if seed is not None:
        torch.manual_seed(int(seed))
        if torch.cuda.is_available():
            torch.cuda.manual_seed_all(int(seed))


def _repeat_batch(batch: dict[str, Any], num_samples: int, prefix: str = "sample") -> dict[str, Any]:
    """Expand a batch of size 1 to ``num_samples`` copies along dim 0."""
    b = int(num_samples)
    if b == 1:
        return {k: (v.clone() if torch.is_tensor(v) else copy.deepcopy(v)) for k, v in batch.items()}
    out: dict[str, Any] = {}
    for k, v in batch.items():
        if torch.is_tensor(v):
            if v.ndim >= 1 and v.shape[0] == 1:
                out[k] = v.repeat(b, *([1] * (v.ndim - 1)))
            else:
                out[k] = v.clone()
        elif k == "example_id_batch":
            base = v[0] if v else prefix
            out[k] = [f"{base}_{i}" for i in range(b)]
        elif k == "chain_ids" and isinstance(v, list) and len(v) == 1:
            out[k] = [list(v[0]) for _ in range(b)]
        else:
            out[k] = copy.deepcopy(v)
    return out


def _attach_chain_summaries(item: dict[str, Any], export_meta: dict[str, Any] | None) -> None:
    if export_meta is None:
        return
    item["export_meta"] = export_meta
    tokens = export_meta.get("tokens")
    if not tokens:
        return
    res_ids = item["residue_type"].detach().cpu()
    pmask = item["padding_mask"].detach().cpu()
    by_chain: dict[str, list[int]] = {}
    for idx, tmeta in enumerate(tokens):
        if idx >= len(res_ids) or not bool(pmask[idx].item()) or tmeta.get("is_hetatm", False):
            continue
        ch = str(tmeta.get("chain", "A"))
        by_chain.setdefault(ch, []).append(int(res_ids[idx].item()))
    chain_seqs = {ch: decode_sequence(ids) for ch, ids in by_chain.items()}
    item["chain_sequences"] = chain_seqs
    bch = export_meta.get("binder_chain")
    if bch and bch in chain_seqs:
        item["binder_sequence"] = chain_seqs[bch]


def _write_design_outputs(
    results: list[dict[str, Any]],
    output_dir: str | Path | None,
    format: str = "cif",
) -> None:
    if output_dir is None:
        return
    out_dir = Path(output_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    ext = "pdb" if format.lower() == "pdb" else "cif"
    writer = write_pdb if ext == "pdb" else write_mmcif
    for item in results:
        out_path = out_dir / f"{item['example_id']}.{ext}"
        writer(
            out_path,
            item["coors"],
            item["residue_type"],
            item["atom_mask"],
            padding_mask=item["padding_mask"],
            export_meta=item.get("export_meta"),
        )
        item["output_path"] = str(out_path)


class HyDeNovoModel:
    """Unified all-atom HyDeNovo-1.0 (NM2-PairFormer + Bio-VA-VAE) inference wrapper."""

    def __init__(
        self,
        proteina: torch.nn.Module,
        config: dict[str, Any],
        vocab: FunctionVocabulary | None = None,
        site_head: Any | None = None,
    ) -> None:
        self.proteina = proteina
        self.config = config
        self.vocab = vocab
        self.site_head = site_head
        self.int8_stats: dict[str, Any] | None = None

    @property
    def flow(self) -> torch.nn.Module:
        return self.proteina.nn  # type: ignore[return-value]

    @property
    def autoencoder(self) -> torch.nn.Module:
        return self.proteina.autoencoder  # type: ignore[return-value]

    @classmethod
    def from_pretrained(
        cls,
        weights_dir: str | Path = "weights",
        *,
        device: str | torch.device = "cuda",
        dtype: torch.dtype | None = torch.bfloat16,
        ae_dtype: torch.dtype | None = None,
        ae_quant_mode: str = "bf16",
        ae_decoder_int8: bool = False,
        site_head_path: str | Path | bool | None = None,
        tri_mult_backend: str | None = None,
        attention_type: str | None = None,
        fuse_projections: bool = True,
        compile: bool = False,
        compile_mode: str = "default",
    ) -> "HyDeNovoModel":
        """Load HyDeNovo-1.0 strictly from safetensors and ``config.json`` (zero external runtime).

        Uses meta-device construction + direct safetensors ``assign=True`` loading to skip
        random CPU weight initialization and external framework startup overhead.
        """
        wdir = Path(weights_dir)
        config = json.loads((wdir / "config.json").read_text())
        flow_path = wdir / config["weights"]["flow"]
        ae_path = wdir / config["weights"]["bio_vavae"]
        vocab_path = wdir / config["weights"].get("func_vocab", "func_vocab.json")
        for req in (flow_path, ae_path):
            if not req.is_file():
                raise FileNotFoundError(
                    f"Missing weight file {req}. Run `bash weights/download.sh` or pass `--weights DIR`."
                )

        vocab = FunctionVocabulary.from_file(vocab_path) if vocab_path.is_file() else None

        dev = torch.device(device)
        nn_cfg = json.loads(json.dumps(config["nn"]))
        nn_cfg["use_torch_compile"] = False
        if dev.type == "cpu":
            nn_cfg["tri_mult_backend"] = "torch"
            nn_cfg["attention_type"] = "torch"
            nn_cfg["norm_type"] = "rmsnorm_torch"
        else:
            if tri_mult_backend is not None:
                nn_cfg["tri_mult_backend"] = tri_mult_backend
            elif nn_cfg.get("tri_mult_backend") == "cuequivariance" and not _cueq_ops_available():
                nn_cfg["tri_mult_backend"] = "torch"
            if attention_type is not None:
                nn_cfg["attention_type"] = attention_type
            elif nn_cfg.get("attention_type") == "cuequivariance" and not _cueq_ops_available():
                nn_cfg["attention_type"] = "torch"

        arch_mode = nn_cfg.get("hydenovo", {}).get("arch_mode", "nm2_pairformer")
        transformer_cls = build_hydenovo_transformer_class(arch_mode, use_external_rfproteina=False)

        cfg_exp: dict[str, Any] = {
            "autoencoder_config": {"nn_ae": config["nn_ae"]},
            "nn": nn_cfg,
            "product_flowmatcher": config["product_flowmatcher"],
            "generation": copy.deepcopy(config["generation"]),
        }

        with torch.device("meta"):
            engine = HyDeNovoEngine(cfg_exp, transformer_cls=transformer_cls)

        load_dev = str(dev) if dev.type == "cuda" else "cpu"
        flow_sd = load_file(str(flow_path), device=load_dev)
        ae_sd = load_file(str(ae_path), device=load_dev)
        merged = dict(flow_sd)
        for k, v in ae_sd.items():
            merged[f"autoencoder.{k}"] = v
        engine.load_state_dict(merged, strict=True, assign=True)
        engine.materialize_non_persistent_buffers(dev)

        for name, t in itertools.chain(engine.named_parameters(), engine.named_buffers()):
            if t.device.type == "meta":  # pragma: no cover
                raise RuntimeError(f"Tensor {name!r} remained on meta device after load")

        if ae_decoder_int8:
            int8_stats = apply_fast_int8_w8a8_decoder(engine.autoencoder)
            int8_stats.update(int8_weight_bytes(engine.autoencoder))
        else:
            int8_stats = None
            if ae_quant_mode != "bf16":
                apply_ptq_or_qat(engine.autoencoder, mode=ae_quant_mode, sr_enabled=False)

        if dtype is not None and dev.type == "cuda":
            engine.nn.to(device=dev, dtype=dtype)
        elif dev.type != "cpu":
            engine.nn.to(device=dev)

        if engine.autoencoder is not None:
            if ae_dtype is not None and dev.type == "cuda" and not ae_decoder_int8:
                engine.autoencoder.to(device=dev, dtype=ae_dtype)
            elif dev.type != "cpu":
                engine.autoencoder.to(device=dev)

        engine.eval()

        if fuse_projections:
            fuse_inference_weights(engine.nn)
            if engine.autoencoder is not None and not ae_decoder_int8:
                fuse_inference_weights(engine.autoencoder)

        if compile:
            engine.nn.compile_trunk(mode=compile_mode, fullgraph=False)
            if engine.autoencoder is not None and not ae_decoder_int8:
                engine.autoencoder.decoder.compile_decoder(mode=compile_mode, fullgraph=False)

        site_head = None
        resolved_sh: Path | None = None
        if site_head_path is False:
            resolved_sh = None
        elif site_head_path is None:
            default_sh = config["weights"].get("site_head")
            if default_sh:
                cand = wdir / default_sh
                if cand.is_file():
                    resolved_sh = cand
        else:
            resolved_sh = Path(site_head_path)
            if not resolved_sh.is_file():
                raise FileNotFoundError(f"SiteHead-v1.5 checkpoint not found: {resolved_sh}")

        if resolved_sh is not None:
            from .sitehead import SiteHeadV15SideBranch

            site_head = SiteHeadV15SideBranch.from_checkpoint(resolved_sh, device=dev)

        instance = cls(engine, config=config, vocab=vocab, site_head=site_head)
        instance.int8_stats = int8_stats
        return instance

    @torch.no_grad()
    def sample_batch(
        self,
        batch: dict[str, Any],
        *,
        func_terms: Sequence[str] | None = None,
        cfg_scale: float = 1.5,
        autocast_bf16: bool = True,
        nsteps: int | None = None,
        n_recycle_schedule: Sequence[Sequence[int]] | None = None,
        extra_gen_args: dict[str, Any] | None = None,
    ) -> list[dict[str, Any]]:
        """Generate all-atom biomolecular structures from a HyDeNovo tensor batch.

        Each returned dict contains ``example_id``, ``coors`` (Angstrom ``[N, 37, 3]``),
        ``residue_type`` (``[N]``), ``atom_mask`` (``[N, 37]``), ``padding_mask`` (``[N]``),
        and ``sequence`` (1-letter string). When the batch was built from a target structure
        (PPI, motif, ligand, nucleic, inverse folding, partial diffusion), coordinates are
        automatically shifted back into the input structure's frame and ``export_meta`` /
        ``chain_sequences`` are attached.
        """
        device = next(self.flow.parameters()).device
        use_amp = autocast_bf16 and device.type == "cuda"

        if getattr(self.proteina, "inf_cfg", None) is None:
            self.proteina.configure_inference(copy.deepcopy(self.config["generation"]), is_inference=True)

        target_centers = batch.get("_target_center_angstrom")
        export_meta = batch.get("_export_meta")
        batch_dev = _move_batch(batch, device)
        if "atom_array_batch" not in batch_dev and isinstance(batch_dev.get("atom_array"), list):
            batch_dev["atom_array_batch"] = batch_dev["atom_array"]
        if "example_id_batch" not in batch_dev and isinstance(batch_dev.get("example_id"), list):
            batch_dev["example_id_batch"] = batch_dev["example_id"]

        orig_inf_cfg = self.proteina.inf_cfg
        if nsteps is not None or n_recycle_schedule is not None or extra_gen_args:
            if isinstance(orig_inf_cfg, dict):
                mod_cfg: Any = copy.deepcopy(orig_inf_cfg)
                if nsteps is not None:
                    nsteps_i = int(nsteps)
                    mod_cfg["args"]["nsteps"] = nsteps_i
                    for dm_cfg in mod_cfg.get("model", {}).values():
                        sched = dm_cfg.get("schedule", {})
                        ts_val = int(sched.get("tail_steps", 0) or 0)
                        tm_val = int(sched.get("tail_step_multiplier", 1) or 1)
                        if ts_val > 0 and nsteps_i < ts_val * max(tm_val, 2):
                            sched["tail_steps"] = 0
                if n_recycle_schedule is not None:
                    mod_cfg["n_recycle_schedule"] = [list(pair) for pair in n_recycle_schedule]
                if extra_gen_args:
                    mod_cfg["args"].update(extra_gen_args)
            else:
                from omegaconf import OmegaConf, open_dict

                mod_cfg = OmegaConf.create(OmegaConf.to_container(orig_inf_cfg, resolve=True))
                with open_dict(mod_cfg):
                    if nsteps is not None:
                        nsteps_i = int(nsteps)
                        mod_cfg.args.nsteps = nsteps_i
                        for dm_cfg in mod_cfg.model.values():
                            ts_val = int(dm_cfg.schedule.get("tail_steps", 0) or 0)
                            tm_val = int(dm_cfg.schedule.get("tail_step_multiplier", 1) or 1)
                            if ts_val > 0 and nsteps_i < ts_val * max(tm_val, 2):
                                dm_cfg.schedule.tail_steps = 0
                    if n_recycle_schedule is not None:
                        mod_cfg.n_recycle_schedule = [list(pair) for pair in n_recycle_schedule]
                    if extra_gen_args:
                        for k, v in extra_gen_args.items():
                            mod_cfg.args[k] = v
            self.proteina.inf_cfg = mod_cfg

        ctx = (
            function_cfg_context(self.proteina, self.vocab, func_terms, cfg_scale=cfg_scale)
            if (func_terms and self.vocab is not None and cfg_scale > 0.0)
            else _nullcontext()
        )
        try:
            with ctx:
                if use_amp:
                    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        results = self.proteina.predict_step(batch_dev, 0)
                else:
                    results = self.proteina.predict_step(batch_dev, 0)
        finally:
            self.proteina.inf_cfg = orig_inf_cfg

        # Restore original target coordinate frame and attach multi-chain / HETATM metadata.
        for i, item in enumerate(results):
            if target_centers is not None and "coors" in item and torch.is_tensor(item["coors"]):
                shift = target_centers[min(i, len(target_centers) - 1)].to(
                    device=item["coors"].device, dtype=item["coors"].dtype
                )
                amask = item.get("atom_mask")
                if amask is not None:
                    item["coors"] = torch.where(amask[..., None], item["coors"] + shift, item["coors"])
                else:
                    item["coors"] = item["coors"] + shift
            _attach_chain_summaries(item, export_meta)
        return results

    @torch.no_grad()
    def generate_monomer(
        self,
        length: int,
        num_samples: int = 1,
        *,
        seed: int | None = None,
        fixed_sequence: str | None = None,
        func_terms: Sequence[str] | None = None,
        cfg_scale: float = 1.5,
        nsteps: int | None = None,
        n_recycle_schedule: Sequence[Sequence[int]] | None = None,
        autocast_bf16: bool = True,
        output_dir: str | Path | None = None,
        format: str = "cif",
    ) -> list[dict[str, Any]]:
        """Generate de novo all-atom protein monomers with zero external dependencies."""
        _set_seed(seed)
        device = next(self.flow.parameters()).device
        batch = make_monomer_batch(
            length,
            batch_size=num_samples,
            device=device,
            fixed_sequence=fixed_sequence,
        )
        if nsteps is not None and n_recycle_schedule is None:
            n_recycle_schedule = [[int(nsteps), 1]]
        results = self.sample_batch(
            batch,
            func_terms=func_terms,
            cfg_scale=cfg_scale,
            autocast_bf16=autocast_bf16,
            nsteps=nsteps,
            n_recycle_schedule=n_recycle_schedule,
        )
        _write_design_outputs(results, output_dir, format=format)
        return results

    @torch.no_grad()
    def generate_ppi_binder(
        self,
        target_path: str | Path,
        binder_length: int,
        num_samples: int = 1,
        *,
        target_chains: Sequence[str] | str | None = None,
        hotspots: Sequence[str | int | tuple[str, int]] | None = None,
        backbone_only: bool = False,
        fix_target_sequence: bool = True,
        seed: int | None = None,
        func_terms: Sequence[str] | None = None,
        cfg_scale: float = 1.5,
        nsteps: int | None = None,
        n_recycle_schedule: Sequence[Sequence[int]] | None = None,
        autocast_bf16: bool = True,
        output_dir: str | Path | None = None,
        format: str = "cif",
    ) -> list[dict[str, Any]]:
        """Design an all-atom protein binder against a target protein PDB/mmCIF."""
        _set_seed(seed)
        device = next(self.flow.parameters()).device
        batch = make_ppi_batch(
            target_path,
            binder_length=binder_length,
            batch_size=num_samples,
            target_chains=target_chains,
            hotspots=hotspots,
            backbone_only=backbone_only,
            fix_target_sequence=fix_target_sequence,
            device=device,
        )
        if nsteps is not None and n_recycle_schedule is None:
            n_recycle_schedule = [[int(nsteps), 1]]
        results = self.sample_batch(
            batch,
            func_terms=func_terms,
            cfg_scale=cfg_scale,
            autocast_bf16=autocast_bf16,
            nsteps=nsteps,
            n_recycle_schedule=n_recycle_schedule,
        )
        _write_design_outputs(results, output_dir, format=format)
        return results

    @torch.no_grad()
    def generate_motif_scaffold(
        self,
        motif_path: str | Path,
        segments: str | Sequence[Any],
        num_samples: int = 1,
        *,
        fix_motif_sequence: bool = True,
        backbone_only: bool = False,
        seed: int | None = None,
        func_terms: Sequence[str] | None = None,
        cfg_scale: float = 1.5,
        nsteps: int | None = None,
        n_recycle_schedule: Sequence[Sequence[int]] | None = None,
        autocast_bf16: bool = True,
        output_dir: str | Path | None = None,
        format: str = "cif",
    ) -> list[dict[str, Any]]:
        """Scaffold a fixed structural motif (e.g. ``segments='30/A15-29/30'``)."""
        _set_seed(seed)
        device = next(self.flow.parameters()).device
        batch = make_motif_batch(
            motif_path,
            segments=segments,
            batch_size=num_samples,
            fix_motif_sequence=fix_motif_sequence,
            backbone_only=backbone_only,
            device=device,
        )
        if nsteps is not None and n_recycle_schedule is None:
            n_recycle_schedule = [[int(nsteps), 1]]
        results = self.sample_batch(
            batch,
            func_terms=func_terms,
            cfg_scale=cfg_scale,
            autocast_bf16=autocast_bf16,
            nsteps=nsteps,
            n_recycle_schedule=n_recycle_schedule,
        )
        _write_design_outputs(results, output_dir, format=format)
        return results

    @torch.no_grad()
    def generate_ligand_binder(
        self,
        target_path: str | Path,
        binder_length: int,
        num_samples: int = 1,
        *,
        ligand_resname: str | None = None,
        ligand_chain: str | None = None,
        keep_protein_chains: Sequence[str] | str | None = None,
        hotspots: Sequence[str | int | tuple[str, int]] | None = None,
        seed: int | None = None,
        func_terms: Sequence[str] | None = None,
        cfg_scale: float = 1.5,
        nsteps: int | None = None,
        n_recycle_schedule: Sequence[Sequence[int]] | None = None,
        autocast_bf16: bool = True,
        output_dir: str | Path | None = None,
        format: str = "cif",
    ) -> list[dict[str, Any]]:
        """Design a de novo protein pocket around a small-molecule HETATM ligand."""
        _set_seed(seed)
        device = next(self.flow.parameters()).device
        batch = make_ligand_binder_batch(
            target_path,
            binder_length=binder_length,
            ligand_resname=ligand_resname,
            ligand_chain=ligand_chain,
            keep_protein_chains=keep_protein_chains,
            hotspots=hotspots,
            batch_size=num_samples,
            device=device,
        )
        if nsteps is not None and n_recycle_schedule is None:
            n_recycle_schedule = [[int(nsteps), 1]]
        results = self.sample_batch(
            batch,
            func_terms=func_terms,
            cfg_scale=cfg_scale,
            autocast_bf16=autocast_bf16,
            nsteps=nsteps,
            n_recycle_schedule=n_recycle_schedule,
        )
        _write_design_outputs(results, output_dir, format=format)
        return results

    @torch.no_grad()
    def generate_nucleic_binder(
        self,
        target_path: str | Path,
        binder_length: int,
        num_samples: int = 1,
        *,
        target_chains: Sequence[str] | str | None = None,
        hotspots: Sequence[str | int | tuple[str, int]] | None = None,
        backbone_only: bool = False,
        seed: int | None = None,
        func_terms: Sequence[str] | None = None,
        cfg_scale: float = 1.5,
        nsteps: int | None = None,
        n_recycle_schedule: Sequence[Sequence[int]] | None = None,
        autocast_bf16: bool = True,
        output_dir: str | Path | None = None,
        format: str = "cif",
    ) -> list[dict[str, Any]]:
        """Design a de novo protein binder against target DNA or RNA strands."""
        _set_seed(seed)
        device = next(self.flow.parameters()).device
        batch = make_nucleic_binder_batch(
            target_path,
            binder_length=binder_length,
            target_chains=target_chains,
            hotspots=hotspots,
            backbone_only=backbone_only,
            batch_size=num_samples,
            device=device,
        )
        if nsteps is not None and n_recycle_schedule is None:
            n_recycle_schedule = [[int(nsteps), 1]]
        results = self.sample_batch(
            batch,
            func_terms=func_terms,
            cfg_scale=cfg_scale,
            autocast_bf16=autocast_bf16,
            nsteps=nsteps,
            n_recycle_schedule=n_recycle_schedule,
        )
        _write_design_outputs(results, output_dir, format=format)
        return results

    def _prepare_structure_batch(
        self,
        structure: str | Path | dict[str, Any],
        num_samples: int,
        *,
        chains: Sequence[str] | str | None = None,
        fixed_sequence: str | None = None,
        prefix: str = "design",
    ) -> dict[str, Any]:
        if isinstance(structure, (str, Path)):
            base = read_protein_structure(structure, chains=chains, device="cpu")
        else:
            base = {k: (v.detach().cpu().clone() if torch.is_tensor(v) else copy.deepcopy(v)) for k, v in structure.items()}
        batch = _repeat_batch(base, num_samples, prefix=prefix)

        # Center coordinates around CA centroid so partial / inverse folding runs in the zero-COM model frame.
        coords = batch["coords"]
        amask = batch["atom37_mask"]
        ca_mask = amask[:, :, 1]
        centers = torch.zeros((coords.shape[0], 3), dtype=torch.float32)
        for bi in range(coords.shape[0]):
            if bool(ca_mask[bi].any().item()):
                c = coords[bi, ca_mask[bi], 1, :].mean(dim=0)
            elif bool(amask[bi].any().item()):
                c = coords[bi][amask[bi]].mean(dim=0)
            else:
                c = torch.zeros(3, dtype=torch.float32)
            centers[bi] = c
            coords[bi] = torch.where(amask[bi][..., None], coords[bi] - c, coords[bi])
        batch["_target_center_angstrom"] = centers

        mask_idx = UNIFIED_ATOM37_ENCODING.token_to_idx["<M>"]
        batch[C_SEQ.full_name].fill_(mask_idx)
        for cond in SEQUENCE_PROBABILITY_CONDITIONS:
            if cond.full_name in batch:
                batch[cond.full_name].fill_(float("nan"))
        if fixed_sequence is not None:
            n = batch["padding_mask"].shape[1]
            if len(fixed_sequence) != n:
                raise ValueError(f"fixed_sequence length {len(fixed_sequence)} != structure length {n}")
            aa1_to_idx = {AA3_TO_1[aa3]: UNIFIED_ATOM37_ENCODING.token_to_idx[aa3] for aa3 in STANDARD_AA}
            seq_ids = [aa1_to_idx[ch] if ch in aa1_to_idx else mask_idx for ch in fixed_sequence.upper()]
            batch[C_SEQ.full_name][:] = torch.tensor(seq_ids, dtype=torch.int64)[None, :]
            _apply_sequence_conditioning(batch)
        return batch

    @torch.no_grad()
    def inverse_fold(
        self,
        structure: str | Path | dict[str, Any],
        num_samples: int = 1,
        *,
        chains: Sequence[str] | str | None = None,
        fixed_sequence: str | None = None,
        seed: int | None = None,
        func_terms: Sequence[str] | None = None,
        cfg_scale: float = 1.5,
        nsteps: int | None = None,
        n_recycle_schedule: Sequence[Sequence[int]] | None = None,
        autocast_bf16: bool = True,
        output_dir: str | Path | None = None,
        format: str = "cif",
    ) -> list[dict[str, Any]]:
        """Fixed-backbone inverse folding (sequence + sidechain design) on an input PDB/mmCIF."""
        _set_seed(seed)
        batch = self._prepare_structure_batch(
            structure,
            num_samples=num_samples,
            chains=chains,
            fixed_sequence=fixed_sequence,
            prefix="invfold",
        )
        if nsteps is not None and n_recycle_schedule is None:
            n_recycle_schedule = [[int(nsteps), 1]]
        results = self.sample_batch(
            batch,
            func_terms=func_terms,
            cfg_scale=cfg_scale,
            autocast_bf16=autocast_bf16,
            nsteps=nsteps,
            n_recycle_schedule=n_recycle_schedule,
            extra_gen_args={"inverse_folding": True},
        )
        _write_design_outputs(results, output_dir, format=format)
        return results

    @torch.no_grad()
    def partial_diffuse(
        self,
        structure: str | Path | dict[str, Any],
        num_samples: int = 1,
        *,
        partial_t_backbone: float | None = None,
        partial_t_latent: float | None = None,
        partial_fraction: float | None = None,
        couple_partial_t: bool = False,
        chains: Sequence[str] | str | None = None,
        fixed_sequence: str | None = None,
        seed: int | None = None,
        func_terms: Sequence[str] | None = None,
        cfg_scale: float = 1.5,
        nsteps: int | None = None,
        n_recycle_schedule: Sequence[Sequence[int]] | None = None,
        autocast_bf16: bool = True,
        output_dir: str | Path | None = None,
        format: str = "cif",
    ) -> list[dict[str, Any]]:
        """Partial-diffusion refinement / diversification starting from an existing PDB/mmCIF."""
        _set_seed(seed)
        if partial_t_backbone is None and partial_t_latent is None and partial_fraction is None:
            partial_fraction = 0.5
        batch = self._prepare_structure_batch(
            structure,
            num_samples=num_samples,
            chains=chains,
            fixed_sequence=fixed_sequence,
            prefix="partial",
        )
        if nsteps is not None and n_recycle_schedule is None:
            n_recycle_schedule = [[int(nsteps), 1]]
        extra: dict[str, Any] = {
            "inverse_folding": False,
            "partial_trajectory_fraction_steps": partial_fraction,
            "partial_t_backbone": partial_t_backbone,
            "partial_t_latent": partial_t_latent,
            "couple_partial_t": bool(couple_partial_t),
        }
        results = self.sample_batch(
            batch,
            func_terms=func_terms,
            cfg_scale=cfg_scale,
            autocast_bf16=autocast_bf16,
            nsteps=nsteps,
            n_recycle_schedule=n_recycle_schedule,
            extra_gen_args=extra,
        )
        _write_design_outputs(results, output_dir, format=format)
        return results

    @torch.no_grad()
    def predict_function(
        self,
        batch_or_path: dict[str, Any] | str | Path,
        *,
        chains: Sequence[str] | str | None = None,
        top_k: int = 20,
        autocast_bf16: bool = True,
    ) -> dict[str, Any]:
        """Run single-pass zero-shot GO / EC / InterPro and 4-channel site prediction."""
        device = next(self.flow.parameters()).device
        batch = (
            read_protein_structure(batch_or_path, chains=chains, center=True, device=device)
            if isinstance(batch_or_path, (str, Path))
            else batch_or_path
        )
        batch_dev = _move_batch(batch, device)
        if autocast_bf16 and device.type == "cuda":
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                return _predict_function(self.proteina, batch_dev, vocab=self.vocab, top_k=top_k)
        return _predict_function(self.proteina, batch_dev, vocab=self.vocab, top_k=top_k)

    @torch.no_grad()
    def predict_sites_v15(
        self,
        batch_or_path: dict[str, Any] | str | Path,
        *,
        chains: Sequence[str] | str | None = None,
        vmask: torch.Tensor | None = None,
        autocast_bf16: bool = True,
    ) -> torch.Tensor:
        """Apo-robust site prediction via the `SiteHead-v1.5` side branch."""
        if self.site_head is None:
            raise RuntimeError(
                "No SiteHead-v1.5 side branch loaded; place `sitehead_v15_unified.safetensors` "
                "in `weights_dir` or pass `site_head_path=` to `from_pretrained`."
            )
        device = next(self.flow.parameters()).device
        batch = (
            read_protein_structure(batch_or_path, chains=chains, center=True, device=device)
            if isinstance(batch_or_path, (str, Path))
            else batch_or_path
        )
        return self.site_head.predict_sites(
            self.proteina, batch, vmask=vmask, autocast_bf16=autocast_bf16
        )

    @torch.no_grad()
    def encode(
        self,
        batch_or_path: dict[str, Any] | str | Path,
        *,
        chains: Sequence[str] | str | None = None,
        center: bool = True,
        autocast_bf16: bool = False,
    ) -> dict[str, torch.Tensor]:
        """Encode an all-atom structure (or PDB/mmCIF path) into 32-D Bio-VA-VAE latents."""
        device = next(self.autoencoder.parameters()).device
        batch = (
            read_protein_structure(batch_or_path, chains=chains, center=center, device=device)
            if isinstance(batch_or_path, (str, Path))
            else batch_or_path
        )
        inp = _normalize_ae_batch(batch, device)
        if autocast_bf16 and device.type == "cuda":
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                return self.autoencoder.encode(inp)
        return self.autoencoder.encode(inp)

    @torch.no_grad()
    def decode(
        self,
        batch: dict[str, Any],
        latents: torch.Tensor | None = None,
        *,
        ca_coors_nm: torch.Tensor | None = None,
        required_atom_mask: torch.Tensor | None = None,
        autocast_bf16: bool = True,
    ) -> dict[str, torch.Tensor]:
        """Decode 32-D Bio-VA-VAE latents back into all-atom coordinates and residue types."""
        device = next(self.autoencoder.parameters()).device
        inp = _normalize_ae_batch(batch, device)
        if latents is not None:
            inp["z_latent"] = latents.to(device, non_blocking=(device.type == "cuda"))
        if ca_coors_nm is not None:
            inp["ca_coors_nm"] = ca_coors_nm.to(device, non_blocking=(device.type == "cuda"))
        elif "ca_coors_nm" not in inp and "coords_nm" in inp:
            inp["ca_coors_nm"] = inp["coords_nm"][..., 1, :]
        req_mask = (
            required_atom_mask.to(device, non_blocking=(device.type == "cuda"))
            if required_atom_mask is not None
            else None
        )
        if autocast_bf16 and device.type == "cuda":
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                return self.autoencoder.decode(inp, required_atom_mask=req_mask)
        return self.autoencoder.decode(inp, required_atom_mask=req_mask)


class _nullcontext:
    def __enter__(self):
        return None

    def __exit__(self, *exc):
        return False
