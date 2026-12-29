"""Non-Collapsing Physical Long-Range Electrostatics, Dipoles & Dispersion for `HyFF-Next-Mol`.

Eliminates Gen-1 `largo`'s degenerate saddle-point collapse (`scale = -4.66e-8, sigma = 72.95 A`) via:
1. **Exact Fixed Physical Coulomb Coupling (`k_e = 14.39964548 eV*A`, `s = 1`, zero global multiplier)**:
   Every partial charge immediately feels physical eV/A Coulomb forces from step 1.
2. **Pauling-Nudged, Softness-Weighted Exact QEq Charge Conservation + Self-Polarization**:
   - Small Pauling electronegativity prior breaks neutral zero-charge symmetry at step 0 without
     destabilizing initial energies (`< 3 meV/atom`).
   - Smooth raw charge bound `q0 = q_max * tanh(raw / q_max)` + positive chemical softness weight
     `w_i = 0.05 + softplus(alpha_i) > 0` enforce exact FP64-accumulated per-graph conservation:
     `q_i = q0_i + (w_i / sum_{j in g} w_j) * (Q_g - sum_{j in g} q0_j)`
     plus quadratic reorganization self-energy `0.5 * (eta_0 / w_i) * (q_i - q0_i)^2`.
3. **Exact Ewald/SPME + Bounded Element-Radius Short-Range Decomposition**:
   - Fixed global reference Gaussian width `sigma_spme = 1.15 A` (`>99.998%` exact `1/r` for `r >= 5.0 A`)
     enables **zero-real-space `GaussianSPME` (`split = None`, static 3D FFT)** in periodic MD while
     matching isolated all-pairs Gaussian Coulomb in molecular batches.
   - Learnable element-specific covalent-radius Gaussian widths `sigma(Z) in [0.30, 1.40] A`
     (`sigma_ij = sqrt(sigma_i^2 + sigma_j^2)`) enter via an exact `O(E)` C2-switched short-range
     difference kernel on the local `5.0 A` neighbor edges.
4. **Non-Collapsing Factored Becke-Johnson (BJ) London Dispersion (`-s6 * b_i * b_j / (r^6 + R0^6)`)**:
   - Strictly positive environment-modulated `b_i = sqrt(C6_i) > 0` initialized from physical D3 priors
     and strictly positive `s_6 >= 0.5`, evaluated on all intra-graph pairs in molecules and minimum-image
     + analytical continuum tail in periodic MD.
5. **Optional O(3)-Equivariant `l=1` Atomic Point Dipoles (`mu_i` from node vector stream)**:
   - Captures anisotropic lone pairs, pi-quadrupoles, and Cl/Br/I halogen sigma-holes via exact
     non-singular Gaussian-screened multipole kernels `B_1(r), B_2(r)` (and derivative B-spline spread
     on the same SPME FFT grid in periodic MD).
"""
from __future__ import annotations

from functools import cached_property
import math

import torch
from torch import nn
import torch.nn.functional as F
from hyff._device import is_nvidia_cuda

try:
    import triton
    import triton.language as tl
    from triton.language.extra.cuda import libdevice
    _HAS_CUDA_TRITON = True
except ImportError:
    triton = None
    tl = None
    libdevice = None
    _HAS_CUDA_TRITON = False

from hyff.kernels.long_range.spme import GaussianSPME, bspline, bspline_moduli, fft_size
from hyff.models.l2_potential import _linear, smooth_switch

COULOMB_EV_A = 14.39964547842567
SQRT_2_OVER_PI = math.sqrt(2.0 / math.pi)
SQRT_2PI = math.sqrt(2.0 * math.pi)
SERIES_T = 0.5

# Taylor coefficients for t = r^2 / (2 * sigma^2) <= 0.5 (relative truncation error < 2e-11)
_B0_COEF = tuple(((-1.0) ** k) / (math.factorial(k) * (2 * k + 1)) for k in range(11))
_B1_COEF = tuple(((-1.0) ** k) / (math.factorial(k) * (2 * k + 3)) for k in range(11))
_B2_COEF = tuple(((-1.0) ** k) / (math.factorial(k) * (2 * k + 5)) for k in range(11))

# Covalent radii in Angstrom for Z = 0..118 (Cordero et al. / Pyykko)
COVALENT_RADII_A = (
    0.20,  # 0
    0.31, 0.28,                                                              # H, He
    1.28, 0.96, 0.84, 0.76, 0.71, 0.66, 0.57, 0.58,                          # Li..Ne
    1.66, 1.41, 1.21, 1.11, 1.07, 1.05, 1.02, 1.06,                          # Na..Ar
    2.03, 1.76, 1.70, 1.60, 1.53, 1.39, 1.39, 1.32, 1.26, 1.24, 1.32, 1.22,  # K..Zn
    1.22, 1.20, 1.19, 1.20, 1.20, 1.16,                                      # Ga..Kr
    2.20, 1.95, 1.90, 1.75, 1.64, 1.54, 1.47, 1.46, 1.42, 1.39, 1.45, 1.44,  # Rb..Cd
    1.42, 1.39, 1.39, 1.38, 1.39, 1.40,                                      # In..Xe
    2.44, 2.15,                                                              # Cs, Ba
    2.07, 2.04, 2.03, 2.01, 1.99, 1.98, 1.98, 1.96, 1.94, 1.92, 1.92, 1.89, 1.90, 1.87, 1.87,  # La..Lu
    1.75, 1.70, 1.62, 1.51, 1.44, 1.41, 1.36, 1.36, 1.32,                    # Hf..Hg
    1.45, 1.46, 1.48, 1.40, 1.50, 1.50,                                      # Tl..Rn
    2.60, 2.21,                                                              # Fr, Ra
    2.15, 2.06, 2.00, 1.96, 1.90, 1.87, 1.80, 1.69, 1.66, 1.68, 1.65,        # Ac..Es (89..99)
    *(1.65 for _ in range(100, 119)),
)

# Pauling electronegativity for Z = 0..118 (approx defaults for noble/actinides)
_PAULING_CHI = {
    1: 2.20, 2: 2.55,
    3: 0.98, 4: 1.57, 5: 2.04, 6: 2.55, 7: 3.04, 8: 3.44, 9: 3.98, 10: 2.55,
    11: 0.93, 12: 1.31, 13: 1.61, 14: 1.90, 15: 2.19, 16: 2.58, 17: 3.16, 18: 2.55,
    19: 0.82, 20: 1.00, 21: 1.36, 22: 1.54, 23: 1.63, 24: 1.66, 25: 1.55, 26: 1.83,
    27: 1.88, 28: 1.91, 29: 1.90, 30: 1.65, 31: 1.81, 32: 2.01, 33: 2.18, 34: 2.55, 35: 2.96, 36: 3.00,
    37: 0.82, 38: 0.95, 39: 1.22, 40: 1.33, 41: 1.60, 42: 2.16, 43: 1.90, 44: 2.20,
    45: 2.28, 46: 2.20, 47: 1.93, 48: 1.69, 49: 1.78, 50: 1.96, 51: 2.05, 52: 2.10, 53: 2.66, 54: 2.60,
    55: 0.79, 56: 0.89,
    72: 1.30, 73: 1.50, 74: 2.36, 75: 1.90, 76: 2.20, 77: 2.20, 78: 2.28, 79: 2.54, 80: 2.00,
    81: 1.62, 82: 2.33, 83: 2.02,
}

# Physical free-atom sqrt(C6) priors in sqrt(eV * A^6) (~ Grimme D3 scale)
_SQRT_C6_OVERRIDES = {
    1: 1.15, 2: 0.70,
    3: 4.50, 4: 3.80, 5: 4.30, 6: 4.15, 7: 3.55, 8: 3.05, 9: 2.55, 10: 2.10,
    11: 6.20, 12: 5.80, 13: 7.20, 14: 7.80, 15: 7.60, 16: 7.50, 17: 6.90, 18: 6.10,
    19: 8.50, 20: 8.00, 35: 9.80, 53: 14.20,
}


def build_element_lr_priors(max_z: int = 118) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    rcov = torch.tensor(COVALENT_RADII_A[: max_z + 1], dtype=torch.float32)
    chi_centered = torch.zeros(max_z + 1, dtype=torch.float32)
    b6_prior = torch.zeros(max_z + 1, dtype=torch.float32)
    for z in range(1, max_z + 1):
        if z in _PAULING_CHI:
            chi = _PAULING_CHI[z]
        elif 57 <= z <= 71:
            chi = 1.15
        elif z >= 89:
            chi = 1.30
        else:
            chi = 1.80
        chi_centered[z] = chi - 2.55
        if z in _SQRT_C6_OVERRIDES:
            b6_prior[z] = _SQRT_C6_OVERRIDES[z]
        else:
            b6_prior[z] = float(min(18.0, 3.6 * ((COVALENT_RADII_A[z] / 0.76) ** 1.35)))
    return rcov, chi_centered, b6_prior


def gaussian_coulomb_b0(r2: torch.Tensor, sigma: torch.Tensor | float, *, transition=None) -> torch.Tensor:
    """Smooth C^infinity `erf(r / (sqrt(2) * sigma)) / r` with exact small-r series."""
    sig = sigma.to(dtype=r2.dtype) if torch.is_tensor(sigma) else float(sigma)
    inv_sig = 1.0 / sig
    a = SQRT_2_OVER_PI * inv_sig
    t = 0.5 * r2 * (inv_sig * inv_sig)
    stable = t <= SERIES_T
    tm = torch.where(stable, t, torch.zeros_like(t))
    poly = torch.full_like(t, _B0_COEF[-1])
    for c in reversed(_B0_COEF[:-1]):
        poly = c + tm * poly
    series_only = stable if transition is None else (t <= SERIES_T / 2)
    rr2 = torch.where(series_only, torch.ones_like(r2), r2)
    r = rr2.sqrt()
    reg = torch.erf(r * (inv_sig * (1.0 / math.sqrt(2.0)))) / r
    if transition is not None:
        return torch.lerp(a * poly, reg, transition(2*t/SERIES_T - 1))
    return torch.where(stable, a * poly, reg)


def gaussian_multipole_b0_b1_b2(
    r2: torch.Tensor, sigma: torch.Tensor | float, *, transition=None
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Return `(B0, B1, B2)` for Gaussian-screened charge & dipole interactions."""
    sig = sigma.to(dtype=r2.dtype) if torch.is_tensor(sigma) else float(sigma)
    inv_sig = 1.0 / sig
    inv_sig2 = inv_sig * inv_sig
    a = SQRT_2_OVER_PI * inv_sig
    t = 0.5 * r2 * inv_sig2
    stable = t <= SERIES_T
    tm = torch.where(stable, t, torch.zeros_like(t))

    p0 = torch.full_like(t, _B0_COEF[-1])
    p1 = torch.full_like(t, _B1_COEF[-1])
    p2 = torch.full_like(t, _B2_COEF[-1])
    for c0, c1, c2 in zip(reversed(_B0_COEF[:-1]), reversed(_B1_COEF[:-1]), reversed(_B2_COEF[:-1])):
        p0 = c0 + tm * p0
        p1 = c1 + tm * p1
        p2 = c2 + tm * p2

    series_only = stable if transition is None else (t <= SERIES_T / 2)
    rr2 = torch.where(series_only, torch.ones_like(r2), r2)
    inv_r2 = 1.0 / rr2
    r = rr2.sqrt()
    exp_t = torch.exp(-torch.where(series_only, torch.zeros_like(t), t))
    b0_reg = torch.erf(r * (inv_sig * (1.0 / math.sqrt(2.0)))) / r
    b1_reg = (b0_reg - a * exp_t) * inv_r2
    b2_reg = (3.0 * b1_reg - (a * inv_sig2) * exp_t) * inv_r2

    if transition is not None:
        w = transition(2*t/SERIES_T - 1)
        return (torch.lerp(a*p0, b0_reg, w), torch.lerp(a*inv_sig2*p1, b1_reg, w),
                torch.lerp(a*inv_sig2*inv_sig2*p2, b2_reg, w))
    b0 = torch.where(stable, a * p0, b0_reg)
    b1 = torch.where(stable, (a * inv_sig2) * p1, b1_reg)
    b2 = torch.where(stable, (a * inv_sig2 * inv_sig2) * p2, b2_reg)
    return b0, b1, b2


if _HAS_CUDA_TRITON:
    @triton.jit
    def _periodic_disp_kernel(
        FRAC, CELL, B6, PHI, GX, GY, GZ, N,
        R0_POW6: tl.constexpr, RCUT: tl.constexpr, SW_WIDTH: tl.constexpr,
        BI: tl.constexpr, BJ: tl.constexpr,
    ):
        pid = tl.program_id(0)
        i = pid * BI + tl.arange(0, BI)
        mi = i < N
        fxi = tl.load(FRAC + 3 * i, mask=mi, other=0.0)
        fyi = tl.load(FRAC + 3 * i + 1, mask=mi, other=0.0)
        fzi = tl.load(FRAC + 3 * i + 2, mask=mi, other=0.0)

        c00 = tl.load(CELL + 0)
        c01 = tl.load(CELL + 1)
        c02 = tl.load(CELL + 2)
        c10 = tl.load(CELL + 3)
        c11 = tl.load(CELL + 4)
        c12 = tl.load(CELL + 5)
        c20 = tl.load(CELL + 6)
        c21 = tl.load(CELL + 7)
        c22 = tl.load(CELL + 8)

        rcut2 = RCUT * RCUT
        inv_w = 1.0 / SW_WIDTH
        phi = tl.zeros((BI,), tl.float32)
        gx = tl.zeros((BI,), tl.float32)
        gy = tl.zeros((BI,), tl.float32)
        gz = tl.zeros((BI,), tl.float32)

        for j0 in range(0, N, BJ):
            j = j0 + tl.arange(0, BJ)
            mj = j < N
            fxj = tl.load(FRAC + 3 * j, mask=mj, other=0.0)
            fyj = tl.load(FRAC + 3 * j + 1, mask=mj, other=0.0)
            fzj = tl.load(FRAC + 3 * j + 2, mask=mj, other=0.0)
            bj = tl.load(B6 + j, mask=mj, other=0.0)

            dfx = fxi[:, None] - fxj[None, :]
            dfy = fyi[:, None] - fyj[None, :]
            dfz = fzi[:, None] - fzj[None, :]
            dfx = dfx - libdevice.rint(dfx)
            dfy = dfy - libdevice.rint(dfy)
            dfz = dfz - libdevice.rint(dfz)

            dx = dfx * c00 + dfy * c10 + dfz * c20
            dy = dfx * c01 + dfy * c11 + dfz * c21
            dz = dfx * c02 + dfy * c12 + dfz * c22
            r2 = dx * dx + dy * dy + dz * dz

            active = (i[:, None] != j[None, :]) & mi[:, None] & mj[None, :] & (r2 < rcut2)
            r2_s = tl.where(active, tl.maximum(r2, 1e-6), 1.0)
            r = tl.sqrt(r2_s)
            u = tl.minimum(tl.maximum((RCUT - r) * inv_w, 0.0), 1.0)
            u2 = u * u
            sw = u2 * u * (10.0 - 15.0 * u + 6.0 * u2)
            dsw_dr = -30.0 * u2 * (1.0 - u) * (1.0 - u) * inv_w

            r4 = r2_s * r2_s
            r6 = r4 * r2_s
            inv_denom = 1.0 / (r6 + R0_POW6)
            k_val = inv_denom * sw
            # d/dr [sw / (r^6 + R0^6)] = dsw_dr / denom - 6 r^5 sw / denom^2; divide by r -> 1/r dK/dr
            dk_over_r = (dsw_dr * inv_denom / r) - 6.0 * r4 * sw * inv_denom * inv_denom

            w_bj = tl.where(active, bj[None, :], 0.0)
            phi += tl.sum(w_bj * k_val, axis=1)
            wh = w_bj * dk_over_r
            gx += tl.sum(wh * dx, axis=1)
            gy += tl.sum(wh * dy, axis=1)
            gz += tl.sum(wh * dz, axis=1)

        tl.store(PHI + i, phi, mask=mi)
        tl.store(GX + i, gx, mask=mi)
        tl.store(GY + i, gy, mask=mi)
        tl.store(GZ + i, gz, mask=mi)
else:
    _periodic_disp_kernel = None


class _PeriodicDispersionFn(torch.autograd.Function):
    """CUDA-graph-safe O(N)-memory periodic minimum-image BJ dispersion for frozen MD."""

    @staticmethod
    def forward(ctx, pos: torch.Tensor, frac_mat: torch.Tensor, cell_mat: torch.Tensor, b6: torch.Tensor, s6: torch.Tensor, r0_pow6: float, rcut: float):
        frac = (pos @ frac_mat).contiguous()
        c_contig = cell_mat.contiguous()
        b6_contig = b6.contiguous()
        n = pos.shape[0]
        phi = torch.empty(n, dtype=torch.float32, device=pos.device)
        gx = torch.empty(n, dtype=torch.float32, device=pos.device)
        gy = torch.empty(n, dtype=torch.float32, device=pos.device)
        gz = torch.empty(n, dtype=torch.float32, device=pos.device)
        _periodic_disp_kernel[(triton.cdiv(n, 64),)](
            frac, c_contig, b6_contig, phi, gx, gy, gz, n,
            R0_POW6=r0_pow6, RCUT=rcut, SW_WIDTH=1.5, BI=64, BJ=64, num_warps=4,
        )
        # E = -0.5 * s6 * sum_i b6_i * phi_i
        e = -0.5 * s6.double() * (b6_contig.double() * phi.double()).sum()
        ctx.save_for_backward(b6_contig, s6, phi, gx, gy, gz)
        return e

    @staticmethod
    def backward(ctx, grad_out):
        if torch.is_grad_enabled():
            raise RuntimeError("Triton periodic dispersion backward is for first-order MD forces only")
        b6, s6, phi, gx, gy, gz = ctx.saved_tensors
        scale = (-grad_out.to(torch.float32)) * s6.to(torch.float32)
        g_vec = torch.stack((gx, gy, gz), dim=-1)
        d_pos = (scale * b6)[:, None] * g_vec
        d_b6 = scale * phi
        return d_pos, None, None, d_b6, None, None, None


class MultipoleGaussianSPME:
    """CUDA-graph-safe zero-real-space periodic SPME supporting BOTH monopoles `q` and dipoles `mu`."""

    @staticmethod
    def mesh_for_cell(cell64, spacing, order):
        """FFT dimensions from the lattice-vector lengths of a detached FP64 CPU cell."""
        return tuple(fft_size(max(order, math.ceil(length / spacing))) for length in cell64.norm(dim=1).tolist())

    def __init__(self, cell: torch.Tensor, sigma: float = 1.15, spacing: float = 0.575, order: int = 6, device="cuda"):
        self.sigma = float(sigma)
        self.order = int(order)
        self.device = torch.device(device)
        cell64 = cell.detach().to(dtype=torch.float64, device="cpu").reshape(3, 3)
        self.mesh = self.mesh_for_cell(cell64, spacing, self.order)
        self.offsets = torch.arange(self.order, device=self.device)
        self.k_tensor = torch.tensor(self.mesh, device=self.device, dtype=torch.long)
        self.k_float = torch.tensor(self.mesh, device=self.device, dtype=torch.float32)

        k1, k2, k3 = self.mesh
        b1 = bspline_moduli(k1, self.order, dtype=torch.float64)
        b2 = bspline_moduli(k2, self.order, dtype=torch.float64)
        b3 = bspline_moduli(k3, self.order, dtype=torch.float64)[: k3 // 2 + 1]
        half = torch.full((k3 // 2 + 1,), 2.0, dtype=torch.float64)
        half[0] = 1.0
        if k3 % 2 == 0:
            half[-1] = 1.0
        self._b_half_cpu = b1[:, None, None] * b2[None, :, None] * (b3 * half)[None, None, :]

        f1 = torch.fft.fftfreq(k1, 1.0 / k1, dtype=torch.float64)
        f2 = torch.fft.fftfreq(k2, 1.0 / k2, dtype=torch.float64)
        f3 = torch.fft.rfftfreq(k3, 1.0 / k3, dtype=torch.float64)
        self._grid_cpu = torch.stack(torch.meshgrid(f1, f2, f3, indexing="ij"), dim=-1)

        self.frac = torch.empty((3, 3), dtype=torch.float64, device=self.device)
        self.grad_scale = torch.empty((3, 3), dtype=torch.float32, device=self.device)
        self.green = torch.empty((k1, k2, k3 // 2 + 1), dtype=torch.float32, device=self.device)
        self.volume = 1.0
        self.update_cell(cell64)

    @cached_property
    def grid(self):
        return self._grid_cpu.to(self.device)

    @cached_property
    def moduli(self):
        return self._b_half_cpu.to(self.device)

    def matches_cell(self, cell: torch.Tensor) -> bool:
        if cell.is_cuda and torch.cuda.is_current_stream_capturing():
            return True
        host_cell = cell.detach().to(device="cpu", dtype=torch.float64).reshape(3, 3)
        return torch.equal(host_cell, self.cell_stamp)

    def update_cell(self, cell: torch.Tensor):
        c64 = cell.detach().to(dtype=torch.float64, device="cpu").reshape(3, 3)
        vol = float(torch.linalg.det(c64).abs())
        frac64 = torch.linalg.inv(c64)
        mvec = self._grid_cpu @ frac64.T
        m2 = mvec.square().sum(dim=-1)
        pref = torch.where(
            m2 > 0,
            self._b_half_cpu / (math.pi * vol * m2.clamp_min(1e-300)),
            torch.zeros_like(m2),
        )
        green64 = pref * torch.exp((-2.0 * (math.pi ** 2) * (self.sigma ** 2)) * m2)
        self.cell_stamp = c64.clone()
        self.volume = vol
        self.frac.copy_(frac64.to(device=self.device))
        # du_alpha / dr_i = (frac * K)_{i, alpha}
        gscale = frac64 * torch.tensor(self.mesh, dtype=torch.float64)[None, :]
        self.grad_scale.copy_(gscale.to(dtype=torch.float32, device=self.device))
        self.green.copy_(green64.to(dtype=torch.float32, device=self.device))

    @staticmethod
    def _bspline_and_deriv(t: torch.Tensor, order: int) -> tuple[torch.Tensor, torch.Tensor]:
        """Return `(M_p(t + j), d/dt M_p(t + j))` of shape `(N, 3, p)`."""
        j = torch.arange(order, dtype=t.dtype, device=t.device)
        x = t[..., None] + j
        w = (j == 0).to(t.dtype).expand(x.shape)
        for n in range(2, order):
            shifted = torch.cat([torch.zeros_like(w[..., :1]), w[..., :-1]], dim=-1)
            w = (x * w + (n - x) * shifted) / (n - 1)
        # w is now M_{p-1}(t + j) for j = 0..p-1
        shifted = torch.cat([torch.zeros_like(w[..., :1]), w[..., :-1]], dim=-1)
        dw = w - shifted
        w_p = (x * w + (order - x) * shifted) / (order - 1)
        return w_p, dw

    def energy(self, q: torch.Tensor, positions: torch.Tensor, mu: torch.Tensor | None = None) -> torch.Tensor:
        """Reduced electrostatic energy (e^2 / A, multiply by COULOMB_EV_A)."""
        p = self.order
        f = positions.to(torch.float64) @ self.frac
        u = (f - torch.floor(f)) * self.k_tensor.to(torch.float64)
        base = torch.floor(u)
        t = (u - base).to(torch.float32)

        idx = (base.long()[..., None] - self.offsets) % self.k_tensor[:, None]
        k1, k2, k3 = self.mesh
        flat = (idx[:, 0, :, None, None] * k2 + idx[:, 1, None, :, None]) * k3 + idx[:, 2, None, None, :]

        qf = q.to(torch.float32)
        if mu is None:
            w = bspline(t, p)
            val = qf[:, None, None, None] * (w[:, 0, :, None, None] * w[:, 1, None, :, None] * w[:, 2, None, None, :])
            e_self = -qf.square().sum() / (self.sigma * SQRT_2PI)
        else:
            w, dw = self._bspline_and_deriv(t, p)
            # Project Cartesian dipole mu (N, 3) into mesh grid coordinate derivatives: mu_u = mu @ grad_scale
            mu_u = mu.to(torch.float32) @ self.grad_scale  # (N, 3)
            wx, wy, wz = w[:, 0], w[:, 1], w[:, 2]
            dwx, dwy, dwz = dw[:, 0], dw[:, 1], dw[:, 2]
            w_xyz = wx[:, :, None, None] * wy[:, None, :, None] * wz[:, None, None, :]
            dip_xyz = (
                mu_u[:, 0, None, None, None] * (dwx[:, :, None, None] * wy[:, None, :, None] * wz[:, None, None, :])
                + mu_u[:, 1, None, None, None] * (wx[:, :, None, None] * dwy[:, None, :, None] * wz[:, None, None, :])
                + mu_u[:, 2, None, None, None] * (wx[:, :, None, None] * wy[:, None, :, None] * dwz[:, None, None, :])
            )
            val = qf[:, None, None, None] * w_xyz + dip_xyz
            e_self = -(
                qf.square().sum() / (self.sigma * SQRT_2PI)
                + mu.to(torch.float32).square().sum() / (3.0 * (self.sigma ** 3) * SQRT_2PI)
            )

        mesh = torch.zeros(k1 * k2 * k3, dtype=torch.float32, device=self.device)
        mesh = mesh.index_add(0, flat.reshape(-1), val.reshape(-1)).view(self.mesh)
        fft_q = torch.fft.rfftn(mesh)
        e_recip = 0.5 * (self.green * (fft_q.real.square() + fft_q.imag.square())).sum()
        return e_recip + e_self


class PhysicalLongRangeModule(nn.Module):
    """Non-collapsing physical electrostatics + optional l=1 dipoles + BJ London dispersion."""

    coulomb_kernel = staticmethod(gaussian_coulomb_b0)
    multipole_kernel = staticmethod(gaussian_multipole_b0_b1_b2)
    isolated_radius_floor_sq = 1e-8

    def __init__(
        self,
        hidden: int,
        chem_dim: int,
        tensor_hidden: int,
        *,
        local_cutoff: float = 5.0,
        switch_width: float = 1.0,
        sigma_spme: float = 1.15,
        spme_spacing: float = 0.575,
        charge_bound: float = 4.5,
        chi_prior_scale: float = 0.04,
        qeq_eta0: float = 4.0,
        use_dispersion: bool = True,
        disp_r0: float = 3.8,
        periodic_disp_cutoff: float = 9.5,
        use_dipoles: bool = False,
        dipole_bound: float = 1.5,
        dense_chunk_threshold: int = 2560,
        dense_chunk_rows: int = 1024,
        max_z: int = 118,
    ):
        super().__init__()
        self.hidden = int(hidden)
        self.chem_dim = int(chem_dim)
        self.tensor_hidden = int(tensor_hidden)
        self.local_cutoff = float(local_cutoff)
        self.switch_width = float(min(switch_width, local_cutoff))
        self.sigma_spme = float(sigma_spme)
        self.spme_spacing = float(spme_spacing)
        self.charge_bound = float(charge_bound)
        self.chi_prior_scale = float(chi_prior_scale)
        self.qeq_eta0 = float(qeq_eta0)
        self.use_dispersion = bool(use_dispersion)
        self.disp_r0_pow6 = float(disp_r0 ** 6)
        self.periodic_disp_cutoff = float(periodic_disp_cutoff)
        self.use_dipoles = bool(use_dipoles)
        self.dipole_bound = float(dipole_bound)
        self.dense_chunk_threshold = int(dense_chunk_threshold)
        self.dense_chunk_rows = int(dense_chunk_rows)
        self.max_z = int(max_z)

        rcov, chi_centered, b6_prior = build_element_lr_priors(self.max_z)
        self.register_buffer("rcov", rcov, persistent=False)
        self.register_buffer("chi_centered", chi_centered, persistent=False)
        self.register_buffer("b6_prior", b6_prior, persistent=False)

        self.norm = nn.LayerNorm(self.hidden)
        # Input concatenates [LN(scalar), chem, alloc_q, alloc_spin] -> 3 scalar LR predictions:
        # [raw_charge, raw_softness, raw_disp_mod]
        in_dim = self.hidden + self.chem_dim + 2
        self.lr_mlp = nn.Sequential(
            _linear(in_dim, self.hidden // 2),
            nn.SiLU(),
            _linear(self.hidden // 2, 3),
        )
        # Small init on final projection so step-0 learned offsets are calm while Pauling prior breaks symmetry
        nn.init.normal_(self.lr_mlp[-1].weight, std=0.01 / math.sqrt(max(1, self.hidden // 2)))
        nn.init.zeros_(self.lr_mlp[-1].bias)

        # Learnable bounded element Gaussian screening logit -> sigma(Z) in [0.30, 1.40] A
        self.sigma_logit = nn.Parameter(torch.zeros(self.max_z + 1))

        if self.use_dispersion:
            # s6 = 0.5 + softplus(s6_raw) >= 0.5 -> strictly positive, initialized near 0.85
            init_s6_raw = math.log(math.expm1(0.35))
            self.disp_s6_raw = nn.Parameter(torch.tensor(init_s6_raw, dtype=torch.float32))
        else:
            self.register_parameter("disp_s6_raw", None)

        if self.use_dipoles:
            self.dipole_head = nn.Linear(self.tensor_hidden, 1, bias=False)
            nn.init.normal_(self.dipole_head.weight, std=0.005 / math.sqrt(self.tensor_hidden))
        else:
            self.dipole_head = None

        self._spme_cache: MultipoleGaussianSPME | None = None

    @property
    def disp_s6(self) -> torch.Tensor:
        return 0.5 + F.softplus(self.disp_s6_raw)

    def predict_atomic_multipoles(
        self,
        scalar: torch.Tensor,
        vector: torch.Tensor,
        chem: torch.Tensor,
        elec_alloc: torch.Tensor,
        z: torch.Tensor,
        batch_idx: torch.Tensor,
        total_charge: torch.Tensor,
        n_graphs: int,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor | None, torch.Tensor | None]:
        """Predict conserved charges `q`, QEq self-energy `e_self`, dispersion `b6`, and dipoles `mu`."""
        with torch.amp.autocast(device_type=scalar.device.type, enabled=False):
            feat = torch.cat([self.norm(scalar).float(), chem.float(), elec_alloc.float()], dim=-1)
            raw = self.lr_mlp(feat)
            raw_q = raw[:, 0] - self.chi_prior_scale * self.chi_centered[z]
            q0 = self.charge_bound * torch.tanh(raw_q / self.charge_bound)
            softness = 0.05 + F.softplus(raw[:, 1])  # strictly > 0.05

            # Exact FP64 per-graph charge conservation
            q0_64 = q0.double()
            w_64 = softness.double()
            sum_q0 = torch.zeros((n_graphs,), dtype=torch.float64, device=scalar.device).index_add_(0, batch_idx, q0_64)
            sum_w = torch.zeros((n_graphs,), dtype=torch.float64, device=scalar.device).index_add_(0, batch_idx, w_64).clamp_min(1e-12)
            residual_q = (total_charge.double().reshape(n_graphs) - sum_q0) / sum_w
            dq_64 = w_64 * residual_q.index_select(0, batch_idx)
            q = (q0_64 + dq_64).to(torch.float32)

            # Quadratic QEq charging penalty 0.5 * (eta0 / w_i) * dq_i^2
            dq = dq_64.to(torch.float32)
            e_self_atom = 0.5 * (self.qeq_eta0 / softness) * dq.square()

            b6 = None
            if self.use_dispersion:
                b6 = self.b6_prior[z] * (0.4 + 1.6 * torch.sigmoid(raw[:, 2]))

            mu = None
            if self.use_dipoles and self.dipole_head is not None:
                mu_raw = self.dipole_head(vector.float()).squeeze(-1)  # (N, 3)
                denom = torch.sqrt(self.dipole_bound ** 2 + mu_raw.square().sum(dim=-1, keepdim=True))
                mu = (self.dipole_bound * mu_raw) / denom

            return q, e_self_atom, b6, mu

    def _short_range_element_coulomb_correction(
        self,
        q: torch.Tensor,
        z: torch.Tensor,
        src: torch.Tensor,
        dst: torch.Tensor,
        dist: torch.Tensor,
        outer_env: torch.Tensor,
    ) -> torch.Tensor:
        """Exact O(E) short-range difference `[K_{sigma_ij}(r) - K_{sigma_spme}(r)] * S(r)`."""
        sigma_atom = (self.rcov[z] * (0.45 + 0.65 * torch.sigmoid(self.sigma_logit[z]))).clamp(0.30, 1.40)
        sigma_ij = torch.sqrt(sigma_atom[src].square() + sigma_atom[dst].square())
        r2 = dist.square()
        dk = (self.coulomb_kernel(r2, sigma_ij) - self.coulomb_kernel(r2, self.sigma_spme)) * outer_env
        return 0.5 * COULOMB_EV_A * q[src] * q[dst] * dk

    def _isolated_all_pairs(
        self,
        pos: torch.Tensor,
        q: torch.Tensor,
        b6: torch.Tensor | None,
        mu: torch.Tensor | None,
        batch_idx: torch.Tensor,
        n_graphs: int,
    ) -> torch.Tensor:
        """Zero-sync all-pairs intra-graph Coulomb (+ dipoles + BJ dispersion) for molecular batches."""
        n = pos.shape[0]
        s6 = self.disp_s6 if self.use_dispersion else None
        idx = torch.arange(n, device=pos.device)

        if n <= self.dense_chunk_threshold:
            d = pos[:, None, :] - pos[None, :, :]
            r2 = d.square().sum(dim=-1)
            if n_graphs == 1:
                mask = idx[:, None] != idx[None, :]
            else:
                mask = (batch_idx[:, None] == batch_idx[None, :]) & (idx[:, None] != idx[None, :])
            r2_safe = torch.where(mask, r2.clamp_min(self.isolated_radius_floor_sq), torch.ones_like(r2))

            if mu is None:
                b0 = self.coulomb_kernel(r2_safe, self.sigma_spme)
                e_mat = COULOMB_EV_A * (q[:, None] * q[None, :]) * b0
            else:
                b0, b1, b2 = self.multipole_kernel(r2_safe, self.sigma_spme)
                mu_i_d = (mu[:, None, :] * d).sum(dim=-1)
                mu_j_d = (mu[None, :, :] * d).sum(dim=-1)
                mu_ij = (mu[:, None, :] * mu[None, :, :]).sum(dim=-1)
                coul = (
                    (q[:, None] * q[None, :]) * b0
                    + (q[:, None] * mu_j_d - q[None, :] * mu_i_d) * b1
                    + (mu_ij * b1 - mu_i_d * mu_j_d * b2)
                )
                e_mat = COULOMB_EV_A * coul

            if b6 is not None and s6 is not None:
                r6 = r2_safe * r2_safe * r2_safe
                e_mat = e_mat - s6 * (b6[:, None] * b6[None, :]) / (r6 + self.disp_r0_pow6)

            e_atom = 0.5 * (e_mat * mask.to(e_mat.dtype)).sum(dim=1)
            out = torch.zeros((n_graphs,), dtype=torch.float64, device=pos.device)
            return out.index_add_(0, batch_idx, e_atom.double())

        # Chunked fallback for huge isolated molecules (>2560 atoms) with O(chunk * N) memory & zero sync
        out = torch.zeros((n_graphs,), dtype=torch.float64, device=pos.device)
        step = self.dense_chunk_rows
        for start in range(0, n, step):
            stop = min(n, start + step)
            rows = idx[start:stop]
            p_row = pos[start:stop]
            q_row = q[start:stop]
            b_idx_row = batch_idx[start:stop]
            d = p_row[:, None, :] - pos[None, :, :]
            r2 = d.square().sum(dim=-1)
            if n_graphs == 1:
                mask = rows[:, None] != idx[None, :]
            else:
                mask = (b_idx_row[:, None] == batch_idx[None, :]) & (rows[:, None] != idx[None, :])
            r2_safe = torch.where(mask, r2.clamp_min(self.isolated_radius_floor_sq), torch.ones_like(r2))

            if mu is None:
                b0 = self.coulomb_kernel(r2_safe, self.sigma_spme)
                e_mat = COULOMB_EV_A * (q_row[:, None] * q[None, :]) * b0
            else:
                mu_row = mu[start:stop]
                b0, b1, b2 = self.multipole_kernel(r2_safe, self.sigma_spme)
                mu_i_d = (mu_row[:, None, :] * d).sum(dim=-1)
                mu_j_d = (mu[None, :, :] * d).sum(dim=-1)
                mu_ij = (mu_row[:, None, :] * mu[None, :, :]).sum(dim=-1)
                e_mat = COULOMB_EV_A * (
                    (q_row[:, None] * q[None, :]) * b0
                    + (q_row[:, None] * mu_j_d - q[None, :] * mu_i_d) * b1
                    + (mu_ij * b1 - mu_i_d * mu_j_d * b2)
                )

            if b6 is not None and s6 is not None:
                b6_row = b6[start:stop]
                r6 = r2_safe * r2_safe * r2_safe
                e_mat = e_mat - s6 * (b6_row[:, None] * b6[None, :]) / (r6 + self.disp_r0_pow6)

            e_atom = 0.5 * (e_mat * mask.to(e_mat.dtype)).sum(dim=1)
            out.index_add_(0, b_idx_row, e_atom.double())
        return out

    def _spme_for_cell(self, cell):
        """Choose the FFT topology per structure and refresh reciprocal factors for the actual cell."""
        solver = self._spme_cache
        if cell.is_cuda and torch.cuda.is_current_stream_capturing():
            if solver is None or solver.device != cell.device:
                raise RuntimeError("Bind a periodic mesh on this device before capturing a fixed-cell CUDA graph")
            return solver

        host_cell = cell.detach().to(device="cpu", dtype=torch.float64).reshape(3, 3)
        mesh = MultipoleGaussianSPME.mesh_for_cell(host_cell, self.spme_spacing, 6)
        if solver is None or solver.device != cell.device or solver.mesh != mesh:
            solver = MultipoleGaussianSPME(host_cell, self.sigma_spme, self.spme_spacing, 6, cell.device)
            self._spme_cache = solver
        elif not solver.matches_cell(host_cell):
            solver.update_cell(host_cell)
        return solver

    def _periodic_single_system(
        self,
        pos: torch.Tensor,
        cell: torch.Tensor,
        q: torch.Tensor,
        b6: torch.Tensor | None,
        mu: torch.Tensor | None,
    ) -> torch.Tensor:
        """Periodic condensed-phase MD: zero-real-space SPME electrostatics + minimum-image BJ dispersion."""
        c0 = cell[0]
        solver = self._spme_for_cell(c0)
        e_elec = COULOMB_EV_A * solver.energy(q, pos, mu=mu).double()

        if b6 is None or not self.use_dispersion:
            return e_elec.reshape(1)

        s6 = self.disp_s6
        frac_mat = solver.frac.to(pos.dtype)
        vol = solver.volume
        r_cut = self.periodic_disp_cutoff

        if _HAS_CUDA_TRITON and not self.disp_s6_raw.requires_grad and is_nvidia_cuda(pos.device):
            e_disp_sum = _PeriodicDispersionFn.apply(
                pos, frac_mat, c0, b6, s6, self.disp_r0_pow6, r_cut
            )
        else:
            n = pos.shape[0]
            frac = pos @ frac_mat
            sw_width = 1.5
            idx = torch.arange(n, device=pos.device)
            e_disp_sum = torch.zeros((), dtype=torch.float64, device=pos.device)
            step = self.dense_chunk_rows
            for start in range(0, n, step):
                stop = min(n, start + step)
                rows = idx[start:stop]
                df = frac[start:stop, None, :] - frac[None, :, :]
                df = df - torch.round(df)
                d = df @ c0
                r2 = d.square().sum(dim=-1)
                mask = (rows[:, None] != idx[None, :]) & (r2 < (r_cut * r_cut))
                r2_safe = torch.where(mask, r2.clamp_min(1e-6), torch.ones_like(r2))
                r_safe = r2_safe.sqrt()
                sw = smooth_switch(r_safe, r_cut, sw_width) * mask.to(pos.dtype)
                r6 = r2_safe * r2_safe * r2_safe
                pair_d = -0.5 * s6 * (b6[start:stop, None] * b6[None, :]) / (r6 + self.disp_r0_pow6) * sw
                e_disp_sum = e_disp_sum + pair_d.double().sum()

        # Isotropic continuum tail integral beyond r_cut: - (2 * pi * s6 / (3 * V * r_cut^3)) * (sum_i b_i)^2
        b_tot = b6.double().sum()
        e_tail = -(2.0 * math.pi * s6.double() / (3.0 * float(vol) * (r_cut ** 3))) * (b_tot * b_tot)
        return (e_elec + e_disp_sum + e_tail).reshape(1)

    def forward(
        self,
        *,
        pos: torch.Tensor,
        scalar: torch.Tensor,
        vector: torch.Tensor,
        chem: torch.Tensor,
        elec_alloc: torch.Tensor,
        z: torch.Tensor,
        src: torch.Tensor,
        dst: torch.Tensor,
        dist: torch.Tensor,
        outer_env: torch.Tensor,
        batch_idx: torch.Tensor,
        total_charge: torch.Tensor,
        n_graphs: int,
        cell: torch.Tensor | None = None,
    ) -> torch.Tensor:
        with torch.amp.autocast(device_type=pos.device.type, enabled=False):
            pos_f = pos.float()
            q, e_self_atom, b6, mu = self.predict_atomic_multipoles(
                scalar, vector, chem, elec_alloc, z, batch_idx, total_charge, n_graphs
            )
            e_sr_edge = self._short_range_element_coulomb_correction(
                q, z, src, dst, dist.float(), outer_env.float()
            )

            e_graph = torch.zeros((n_graphs,), dtype=torch.float64, device=pos.device)
            e_graph.index_add_(0, batch_idx, e_self_atom.double())
            e_graph.index_add_(0, batch_idx[dst], e_sr_edge.double())

            if cell is not None and n_graphs == 1:
                e_global = self._periodic_single_system(pos_f, cell.float(), q, b6, mu)
            else:
                e_global = self._isolated_all_pairs(pos_f, q, b6, mu, batch_idx, n_graphs)

            return e_graph + e_global
