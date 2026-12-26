"""Embedded standalone inference runtime for HyDeNovo-1.0.

Contains a self-contained, zero-external-dependency subset of the RFD4-Proteina
(BSD-3-Clause) neural backbone, Bio-VA-VAE autoencoder, product-space flow matcher,
and pure-Python structure I/O.
"""
from __future__ import annotations

from .autoencoder import BioVAVAEAutoEncoder, DecoderTransformer, EncoderTransformer
from .blocks import (
    MultiheadAttnAndTransition,
    PairReprUpdate,
    fuse_inference_weights,
    invalidate_fused_weights,
)
from .engine import HyDeNovoEngine
from .flow_matcher import ProductSpaceFlowMatcher, RDNFlowMatcher
from .norm import CompiledRMSNorm, make_norm, set_norm_type
from .structure_io import decode_sequence, make_monomer_batch, read_protein_structure, write_mmcif, write_pdb
from .transformer import LocalLatentsTransformer
from .vocab import (
    AA1_TO_3,
    AA3_TO_1,
    NUM_TOKEN_TYPES,
    STANDARD_AA,
    UNIFIED_ATOM37_ENCODING,
    TokenType,
    get_allowed_residue_type_mask,
    get_atom_mask,
)

__all__ = [
    "HyDeNovoEngine",
    "LocalLatentsTransformer",
    "BioVAVAEAutoEncoder",
    "EncoderTransformer",
    "DecoderTransformer",
    "ProductSpaceFlowMatcher",
    "RDNFlowMatcher",
    "MultiheadAttnAndTransition",
    "PairReprUpdate",
    "fuse_inference_weights",
    "invalidate_fused_weights",
    "CompiledRMSNorm",
    "make_norm",
    "set_norm_type",
    "TokenType",
    "NUM_TOKEN_TYPES",
    "STANDARD_AA",
    "AA3_TO_1",
    "AA1_TO_3",
    "UNIFIED_ATOM37_ENCODING",
    "get_allowed_residue_type_mask",
    "get_atom_mask",
    "make_monomer_batch",
    "decode_sequence",
    "write_mmcif",
    "write_pdb",
    "read_protein_structure",
]
