"""Pointwise quintic Hermite interpolation of a frozen radial function."""
import math

import torch
from torch import nn


class QuinticTable(nn.Module):
    """Pointwise C2 Hermite table; values and both jets are compiled in FP64.

    The compiler supports Bessel, Gaussian and arbitrary frozen radial branches.
    Forward-mode differentiation is used at setup only. Coordinate forces during
    inference differentiate the polynomial itself.
    """
    def __init__(self, coefficients, cutoff, lower=0.0):
        super().__init__()
        self.register_buffer("coefficients", coefficients.contiguous())
        self.register_buffer("inner_zbl", None)
        self.cutoff, self.lower = float(cutoff), float(lower)
        self.intervals = len(coefficients)
        self.inverse_spacing = self.intervals/(self.cutoff-self.lower)

    @classmethod
    def compile(cls, function, cutoff, intervals=512, lower=0.0):
        if isinstance(intervals, bool) or int(intervals) != intervals or intervals < 2:
            raise ValueError("At least two integer spline intervals are required")
        if not 0 <= lower < cutoff or not math.isfinite(cutoff):
            raise ValueError("Invalid radial table domain")
        x = torch.linspace(lower, cutoff, int(intervals)+1, dtype=torch.float64)
        tangent = torch.ones_like(x)
        with torch.enable_grad():
            def first(t):
                return torch.func.jvp(function, (t,), (torch.ones_like(t),))[1]
            value, slope = torch.func.jvp(function, (x,), (tangent,))
            curvature = torch.func.jvp(first, (x,), (tangent,))[1]
        h = (cutoff-lower)/intervals
        a0, a1, a2 = value[:-1], h*slope[:-1], 0.5*h*h*curvature[:-1]
        residual = value[1:]-a0-a1-a2
        slope_residual = h*slope[1:]-a1-2*a2
        curvature_residual = h*h*curvature[1:]-2*a2
        coefficients = torch.stack((
            a0, a1, a2, 10*residual-4*slope_residual+0.5*curvature_residual,
            -15*residual+7*slope_residual-curvature_residual,
            6*residual-3*slope_residual+0.5*curvature_residual,
        ), dim=1).detach()
        if not bool(torch.isfinite(coefficients).all()):
            raise ValueError("Nonfinite frozen radial function or derivatives")
        return cls(coefficients, cutoff, lower)

    def forward(self, distance):
        coordinate = ((distance-self.lower)*self.inverse_spacing).clamp(0.0, float(self.intervals))
        index = coordinate.floor().long().clamp(max=self.intervals-1)
        x = (coordinate-index.to(coordinate.dtype))[..., None]
        result = self.coefficients[index, 5]
        for power in range(4, -1, -1):
            result = result*x+self.coefficients[index, power]
        return result
