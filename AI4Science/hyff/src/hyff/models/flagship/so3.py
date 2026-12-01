"""SO(3) utilities for HyFF-Next-v2: real spherical harmonics of any degree,
edge-aligned Wigner-D blocks, m-truncated edge-frame layouts and exact
spherical quadrature (Lebedev / Gauss product) grids.

Conventions (identical to ``hyff.models.axial_l4_potential.spherical_harmonics``
for l <= 4): real SH without Condon-Shortley phase, component normalization
mean_{S^2}(Y_lm^2) = 1 (so sum_m Y_lm^2 = 2l+1 and Y_00 = 1), order m = -l..l
inside each l, flat index l*l + l + m.  Y_{l,+m} ~ cos(m phi), Y_{l,-m} ~ sin(m phi).

Wigner-D blocks are computed from the SH themselves:  Y_l(R n) = D^l(R) Y_l(n)
for every rotation R, so with fixed sample points N (full row rank Y_l(N))
D^l(R) = Y_l(R N) pinv(Y_l(N)).  This is exact (to float rounding), needs no
Euler angles, is automatically consistent with the SH convention, and is a
polynomial (hence smooth) function of the frame vectors.
"""
from __future__ import annotations

import math
from functools import lru_cache

import numpy as np
import torch


def n_sh(lmax: int) -> int:
    return (lmax + 1) ** 2


def degree_index(lmax: int) -> tuple[int, ...]:
    return tuple(l for l in range(lmax + 1) for _ in range(2 * l + 1))


def _double_factorial(n: int) -> float:
    out = 1.0
    while n > 1:
        out *= n
        n -= 2
    return out


@lru_cache(maxsize=None)
def _sh_norms(lmax: int) -> tuple[tuple[float, ...], ...]:
    """N_lm = sqrt((2l+1) (l-m)!/(l+m)!) * (sqrt(2) if m > 0), no Condon-Shortley phase."""
    out = []
    for l in range(lmax + 1):
        row = []
        for m in range(l + 1):
            v = math.sqrt((2 * l + 1) * math.factorial(l - m) / math.factorial(l + m))
            row.append(v * (math.sqrt(2.0) if m > 0 else 1.0))
        out.append(tuple(row))
    return tuple(out)


_SH_NORMS = {L: _sh_norms(L) for L in range(0, 9)}   # plain dict: traceable by torch.compile(fullgraph)


def spherical_harmonics(u: torch.Tensor, lmax: int) -> torch.Tensor:
    """Real SH of unit vectors u [..., 3] -> [..., (lmax+1)^2] (polynomials in x, y, z)."""
    x, y, z = u.unbind(-1)
    norms = _SH_NORMS[lmax] if lmax in _SH_NORMS else _sh_norms(lmax)
    # Re/Im of (x + i y)^m
    cm, sm = [torch.ones_like(x)], [torch.zeros_like(x)]
    for m in range(1, lmax + 1):
        cm.append(x * cm[-1] - y * sm[-1])
        sm.append(x * sm[-1] + y * cm[-2])
    # Pbar_l^m(z) = P_l^m(z) / rho^m (polynomial in z, no CS phase)
    pbar = {}
    for m in range(lmax + 1):
        pmm = torch.full_like(z, _double_factorial(2 * m - 1))
        pbar[(m, m)] = pmm
        if m + 1 <= lmax:
            pbar[(m + 1, m)] = (2 * m + 1) * z * pmm
        for l in range(m + 2, lmax + 1):
            pbar[(l, m)] = ((2 * l - 1) * z * pbar[(l - 1, m)] - (l + m - 1) * pbar[(l - 2, m)]) / (l - m)
    comps = []
    for l in range(lmax + 1):
        for m in range(-l, l + 1):
            a = abs(m)
            trig = cm[a] if m >= 0 else sm[a]
            comps.append(norms[l][a] * pbar[(l, a)] * trig)
    return torch.stack(comps, dim=-1)


# --------------------------------------------------------------------------------------
# Edge frames and Wigner-D blocks
# --------------------------------------------------------------------------------------

def edge_frame(u: torch.Tensor) -> torch.Tensor:
    """Rotation matrices R [E, 3, 3] with R u = z_hat (rows e1, e2, u).

    The roll about u is fixed by a reference axis chosen by a hard switch; every
    quantity built by HyFF-Next-v2 is exactly roll-invariant, so the switch does
    not create discontinuities of energies or forces.  The reference axis keeps
    |a - (a.u) u| >= 0.6, so the frame is well conditioned and differentiable.
    """
    ex = torch.zeros_like(u)
    ex[:, 0] = 1.0
    ey = torch.zeros_like(u)
    ey[:, 1] = 1.0
    ref = torch.where((u[:, 0].abs() < 0.8)[:, None], ex, ey)
    e1 = ref - (ref * u).sum(-1, keepdim=True) * u
    e1 = e1 / torch.linalg.vector_norm(e1, dim=-1, keepdim=True)
    e2 = torch.cross(u, e1, dim=-1)
    return torch.stack((e1, e2, u), dim=1)


@lru_cache(maxsize=None)
def _sample_points(lmax: int) -> np.ndarray:
    """Well-conditioned fixed sample points for the Wigner-D reconstruction (Fibonacci sphere)."""
    k = 2 * (2 * lmax + 1)
    i = np.arange(k) + 0.5
    zc = 1 - 2 * i / k
    phi = i * math.pi * (3 - math.sqrt(5)) + 0.3
    r = np.sqrt(1 - zc ** 2)
    pts = np.stack((r * np.cos(phi), r * np.sin(phi), zc), -1)
    # small fixed rotation so no point is on a symmetry axis
    a, b = 0.37, 0.71
    rz = np.array([[math.cos(a), -math.sin(a), 0], [math.sin(a), math.cos(a), 0], [0, 0, 1]])
    rx = np.array([[1, 0, 0], [0, math.cos(b), -math.sin(b)], [0, math.sin(b), math.cos(b)]])
    return pts @ (rz @ rx).T


@lru_cache(maxsize=None)
def _wigner_pinv(lmax: int) -> tuple[np.ndarray, np.ndarray]:
    pts = _sample_points(lmax)
    y = spherical_harmonics(torch.from_numpy(pts), lmax).numpy()  # [K, nsh]
    pinvs = []
    for l in range(lmax + 1):
        yl = y[:, l * l:(l + 1) ** 2].T  # [2l+1, K]
        pinv = np.linalg.pinv(yl)       # [K, 2l+1]
        cond = np.linalg.cond(yl)
        if cond > 50:
            raise RuntimeError(f'ill-conditioned Wigner sample set for l={l}: cond={cond:.1f}')
        pinvs.append(pinv)
    return pts, pinvs


class EdgeLayout:
    """Index bookkeeping of the m-truncated edge frame.

    Kept edge-frame components: (l, m) with |m| <= min(l, mmax), grouped by m:
    m = 0 block (l = 0..L), then for m = 1..mmax a '+m' block and a '-m' block
    (each l = m..L).  ``kept_flat`` lists their flat SH indices in this order.
    """

    def __init__(self, lmax: int, mmax: int):
        self.lmax, self.mmax = int(lmax), int(min(mmax, lmax))
        kept, blocks = [], []
        ls0 = list(range(self.lmax + 1))
        blocks.append((0, len(kept), len(ls0)))
        kept += [l * l + l for l in ls0]
        for m in range(1, self.mmax + 1):
            ls = list(range(m, self.lmax + 1))
            start = len(kept)
            kept += [l * l + l + m for l in ls]
            kept += [l * l + l - m for l in ls]
            blocks.append((m, start, len(ls)))
        self.kept_flat = tuple(kept)
        self.n_kept = len(kept)
        self.blocks = tuple(blocks)  # (m, start, n_l): rows start..start+n_l (+m), next n_l rows (-m)
        # radial-modulation groups: one coefficient per (m, l) shared by +m/-m
        group = []
        g = 0
        for l in ls0:
            group.append(g + l)
        g += len(ls0)
        for m in range(1, self.mmax + 1):
            ls = list(range(m, self.lmax + 1))
            group += [g + i for i in range(len(ls))] * 2
            g += len(ls)
        self.radial_group = tuple(group)
        self.n_radial_groups = g
        # per-l rows of the kept set (for blockwise Wigner products)
        self.rows_per_l = []
        for l in range(self.lmax + 1):
            rows = [i for i, f in enumerate(kept) if l * l <= f < (l + 1) ** 2]
            ms = [kept[i] - (l * l + l) for i in rows]
            self.rows_per_l.append((tuple(rows), tuple(ms)))


def wigner_blocks(rot: torch.Tensor, lmax: int, layout: EdgeLayout) -> list[torch.Tensor]:
    """Per l, the kept rows of D^l(R): list of [E, k_l, 2l+1] (k_l = #kept m for this l)."""
    pts, pinvs = _wigner_pinv(lmax)
    p = torch.as_tensor(pts, dtype=rot.dtype, device=rot.device)       # [K, 3]
    rp = torch.einsum('eij,kj->eki', rot, p)                              # R n_k  [E, K, 3]
    y = spherical_harmonics(rp, lmax)                                     # [E, K, nsh]
    out = []
    for l in range(lmax + 1):
        _, ms = layout.rows_per_l[l]
        sel = [l * l + l + m for m in ms]
        yl = y[:, :, sel]                                                 # [E, K, k_l]
        pinv = torch.as_tensor(pinvs[l], dtype=rot.dtype, device=rot.device)  # [K, 2l+1]
        out.append(torch.einsum('ekr,kc->erc', yl, pinv))                 # [E, k_l, 2l+1]
    return out


def rotate_to_edge(x: torch.Tensor, blocks: list[torch.Tensor], layout: EdgeLayout) -> torch.Tensor:
    """x [E, nsh, C] (global frame) -> [E, n_kept, C] (edge frame, kept order)."""
    parts = []
    for l, d in enumerate(blocks):
        parts.append(torch.bmm(d, x[:, l * l:(l + 1) ** 2]))           # [E, k_l, C]
    stacked = torch.cat(parts, dim=1)                                     # rows grouped by l
    return stacked[:, _l_to_kept_perm(layout)]


def rotate_from_edge(y: torch.Tensor, blocks: list[torch.Tensor], layout: EdgeLayout) -> torch.Tensor:
    """y [E, n_kept, C] (edge frame, kept order) -> [E, nsh, C] (global frame)."""
    by_l = y[:, _kept_to_l_perm(layout)]
    parts, start = [], 0
    for l, d in enumerate(blocks):
        k = d.shape[1]
        parts.append(torch.bmm(d.transpose(1, 2), by_l[:, start:start + k]))  # [E, 2l+1, C]
        start += k
    return torch.cat(parts, dim=1)


@lru_cache(maxsize=None)
def _perms(lmax: int, mmax: int):
    layout = EdgeLayout(lmax, mmax)
    order_by_l = []  # position in "grouped by l" stacking -> kept index
    for l in range(lmax + 1):
        rows, _ = layout.rows_per_l[l]
        order_by_l += list(rows)
    l_to_kept = [0] * layout.n_kept
    for pos, kept_idx in enumerate(order_by_l):
        l_to_kept[kept_idx] = pos
    return tuple(l_to_kept), tuple(order_by_l)


def _l_to_kept_perm(layout: EdgeLayout):
    return list(_perms(layout.lmax, layout.mmax)[0])


def _kept_to_l_perm(layout: EdgeLayout):
    return list(_perms(layout.lmax, layout.mmax)[1])


# --------------------------------------------------------------------------------------
# Spherical quadrature
# --------------------------------------------------------------------------------------

@lru_cache(maxsize=None)
def sphere_grid(degree: int) -> tuple[np.ndarray, np.ndarray, str]:
    """Return the normalized Lebedev rule used by the trained spherical projection."""
    try:
        from scipy.integrate import lebedev_rule
    except ImportError as exc:
        raise RuntimeError("Flagship models require scipy.integrate.lebedev_rule (SciPy >= 1.15).") from exc
    orders = (3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 35, 41, 47, 53, 59)
    order = next((order for order in orders if order >= degree), None)
    if order is None:
        raise ValueError(f"No trained Lebedev quadrature supports degree {degree}")
    x, w = lebedev_rule(order)
    return x.T.copy(), w / w.sum(), f'lebedev{order}_{x.shape[1]}'


# --------------------------------------------------------------------------------------
# Dense kept-row Wigner matrix (fast path): one GEMM to build, one bmm per rotation
# --------------------------------------------------------------------------------------

@lru_cache(maxsize=None)
def _dense_tables(lmax: int, mmax: int):
    """(points [K,3], kept SH columns [n_kept], P_full [K, nsh], block mask [n_kept, nsh])."""
    pts, pinvs = _wigner_pinv(lmax)
    layout = EdgeLayout(lmax, mmax)
    nsh = n_sh(lmax)
    p_full = np.zeros((pts.shape[0], nsh))
    for l in range(lmax + 1):
        p_full[:, l * l:(l + 1) ** 2] = pinvs[l]
    deg = degree_index(lmax)
    mask = np.zeros((layout.n_kept, nsh))
    for i, f in enumerate(layout.kept_flat):
        l = deg[f]
        mask[i, l * l:(l + 1) ** 2] = 1.0
    return pts, list(layout.kept_flat), p_full, mask


def dense_table_tensors(lmax: int, mmax: int):
    """Constant tables of wigner_dense as float64/long tensors (for registration as model buffers)."""
    pts, kept, p_full, mask = _dense_tables(lmax, mmax)
    return (torch.as_tensor(pts, dtype=torch.float64), torch.as_tensor(kept, dtype=torch.long),
            torch.as_tensor(p_full, dtype=torch.float64), torch.as_tensor(mask, dtype=torch.float64))


def wigner_dense_from_tables(rot: torch.Tensor, lmax: int, pts, kept, p_full, mask) -> torch.Tensor:
    """Same as wigner_dense with the constant tables supplied as tensors (pure tensor ops, fullgraph-safe)."""
    rp = torch.einsum('eij,kj->eki', rot, pts.to(rot.dtype))
    y = spherical_harmonics(rp, lmax).index_select(2, kept)
    d = torch.matmul(y.transpose(1, 2), p_full.to(rot.dtype))
    return d * mask.to(rot.dtype)


def wigner_dense(rot: torch.Tensor, lmax: int, mmax: int) -> torch.Tensor:
    """Kept rows (|m| <= mmax, kept order) of the block-diagonal D(R): [E, n_kept, (L+1)^2].

    D[e, i, j] = sum_k Y_{f_i}(R_e n_k) P[k, j] on the l(f_i) = l(j) block, zero elsewhere.
    """
    pts, kept, p_full, mask = _dense_tables(lmax, mmax)
    dt, dev = rot.dtype, rot.device
    p = torch.as_tensor(pts, dtype=dt, device=dev)
    rp = torch.einsum('eij,kj->eki', rot, p)                                  # [E, K, 3]
    y = spherical_harmonics(rp, lmax)[:, :, kept]                             # [E, K, n_kept]
    d = torch.matmul(y.transpose(1, 2), torch.as_tensor(p_full, dtype=dt, device=dev))   # [E, n_kept, nsh]
    return d * torch.as_tensor(mask, dtype=dt, device=dev)
