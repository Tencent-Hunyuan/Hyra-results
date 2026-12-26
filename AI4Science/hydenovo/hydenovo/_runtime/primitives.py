"""OpenFold Linear / LayerNorm primitives (pure PyTorch, zero scipy dependency).

Derived from OpenFold (Apache-2.0) and RFD4-Proteina (BSD-3-Clause).
"""
from __future__ import annotations

import math
from collections.abc import Callable, Sequence

import torch
import torch.nn as nn

# Standard deviation of a unit normal truncated to [-2, 2].
_TRUNC_STD_2 = 0.87962566103423978


def permute_final_dims(tensor: torch.Tensor, inds: Sequence[int]) -> torch.Tensor:
    zero_index = -1 * len(inds)
    first_inds = list(range(len(tensor.shape[:zero_index])))
    return tensor.permute(first_inds + [zero_index + i for i in inds])


def _calculate_fan(linear_weight_shape: tuple[int, ...], fan: str = "fan_in") -> float:
    fan_out, fan_in = linear_weight_shape
    if fan == "fan_in":
        return float(fan_in)
    if fan == "fan_out":
        return float(fan_out)
    if fan == "fan_avg":
        return 0.5 * float(fan_in + fan_out)
    raise ValueError(f"Invalid fan option: {fan!r}")


def trunc_normal_init_(weights: torch.Tensor, scale: float = 1.0, fan: str = "fan_in") -> None:
    if weights.device.type == "meta":
        return
    f = _calculate_fan(tuple(weights.shape), fan)
    std = math.sqrt(scale / max(1.0, f)) / _TRUNC_STD_2
    with torch.no_grad():
        nn.init.trunc_normal_(weights, mean=0.0, std=std, a=-2.0 * std, b=2.0 * std)


def lecun_normal_init_(weights: torch.Tensor) -> None:
    trunc_normal_init_(weights, scale=1.0)


def he_normal_init_(weights: torch.Tensor) -> None:
    trunc_normal_init_(weights, scale=2.0)


def glorot_uniform_init_(weights: torch.Tensor) -> None:
    if weights.device.type != "meta":
        nn.init.xavier_uniform_(weights, gain=1.0)


def final_init_(weights: torch.Tensor) -> None:
    if weights.device.type != "meta":
        with torch.no_grad():
            weights.fill_(0.0)


def gating_init_(weights: torch.Tensor) -> None:
    if weights.device.type != "meta":
        with torch.no_grad():
            weights.fill_(0.0)


def normal_init_(weights: torch.Tensor) -> None:
    if weights.device.type != "meta":
        nn.init.kaiming_normal_(weights, nonlinearity="linear")


class Linear(nn.Linear):
    """Linear layer with AlphaFold / OpenFold initializations and identical state_dict keys."""

    def __init__(
        self,
        in_dim: int,
        out_dim: int,
        bias: bool = True,
        init: str = "default",
        init_fn: Callable[[torch.Tensor, torch.Tensor | None], None] | None = None,
    ) -> None:
        super().__init__(in_dim, out_dim, bias=bias)
        if self.weight.device.type == "meta":
            return

        if bias and self.bias is not None:
            with torch.no_grad():
                self.bias.fill_(0.0)

        if init_fn is not None:
            init_fn(self.weight, self.bias)
        elif init == "default":
            lecun_normal_init_(self.weight)
        elif init == "relu":
            he_normal_init_(self.weight)
        elif init == "glorot":
            glorot_uniform_init_(self.weight)
        elif init == "gating":
            gating_init_(self.weight)
            if bias and self.bias is not None:
                with torch.no_grad():
                    self.bias.fill_(1.0)
        elif init == "normal":
            normal_init_(self.weight)
        elif init == "final":
            final_init_(self.weight)
        else:
            raise ValueError(f"Invalid init string: {init!r}")


class LayerNorm(nn.Module):
    """OpenFold LayerNorm supporting optional bias with exact state_dict keys."""

    def __init__(self, c_in: int, eps: float = 1e-5, bias: bool = True) -> None:
        super().__init__()
        self.c_in = (c_in,)
        self.eps = eps
        self.weight = nn.Parameter(torch.ones(c_in))
        self.bias = nn.Parameter(torch.zeros(c_in)) if bias else None

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return nn.functional.layer_norm(x, self.c_in, self.weight, self.bias, self.eps)
