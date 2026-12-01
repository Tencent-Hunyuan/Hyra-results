"""Fixed-cell computations used by the flagship force and stress evaluator."""
import math

import torch
from torch import nn

from hyff.models.next_mol_lr import COULOMB_EV_A, SQRT_2PI, MultipoleGaussianSPME


class PeriodicMultipoleMesh(nn.Module):
    """Bind the mesh dimensions once and differentiate the Gaussian reciprocal sum through the cell."""

    def __init__(self, term, cell):
        super().__init__()
        solver = MultipoleGaussianSPME(cell, term.sigma_spme, term.spme_spacing, 6, cell.device)
        self.mesh = solver.mesh
        self.order = solver.order
        self.sigma = term.sigma_spme
        self.rcut = term.periodic_disp_cutoff
        self.r0_pow6 = term.disp_r0_pow6
        for name, value in (("grid",solver._grid_cpu),("moduli",solver._b_half_cpu),
                            ("mesh_size",solver.k_tensor),("offsets",solver.offsets)):
            self.register_buffer(name,value.to(cell.device),persistent=False)

    def forward(self, positions, cell, charge, b6, dipole, dispersion_scale):
        c = cell.reshape(3,3)
        inverse = torch.linalg.inv_ex(c.double())[0]
        volume = torch.linalg.det(c.double()).abs()
        m2 = (self.grid @ inverse.T).square().sum(-1)
        green = torch.where(m2 > 0, self.moduli * torch.exp(-2*math.pi**2*self.sigma**2*m2)
                            / (math.pi*volume*m2.clamp_min(1.e-30)),0).to(charge.dtype)
        frac = positions.double() @ inverse
        u = (frac-torch.floor(frac))*self.mesh_size
        base = torch.floor(u)
        indices = (base.long()[...,None]-self.offsets) % self.mesh_size[:,None]
        k1,k2,k3 = self.mesh
        flat = ((indices[:,0,:,None,None]*k2+indices[:,1,None,:,None])*k3+indices[:,2,None,None,:])
        w,dw = MultipoleGaussianSPME._bspline_and_deriv((u-base).to(charge.dtype),self.order)
        value = charge[:,None,None,None]*w[:,0,:,None,None]*w[:,1,None,:,None]*w[:,2,None,None,:]
        self_energy = -charge.square().sum()/(self.sigma*SQRT_2PI)
        if dipole is not None:
            projected = dipole @ (inverse*self.mesh_size).to(dipole.dtype)
            for axis in range(3):
                terms = [dw[:,j] if axis==j else w[:,j] for j in range(3)]
                value = value + (projected[:,axis,None,None,None]*terms[0][:,:,None,None]
                                 *terms[1][:,None,:,None]*terms[2][:,None,None,:])
            self_energy = self_energy-dipole.square().sum()/(3*self.sigma**3*SQRT_2PI)
        mesh = charge.new_zeros(k1*k2*k3).index_add(0,flat.reshape(-1),value.reshape(-1)).view(self.mesh)
        spectrum = torch.fft.rfftn(mesh)
        energy = COULOMB_EV_A*(.5*(green*(spectrum.real.square()+spectrum.imag.square())).double().sum()
                               + self_energy.double())
        if b6 is None:
            return energy.reshape(1)
        from .dispersion import PeriodicDispersion
        dispersion = PeriodicDispersion.apply(frac, c, b6, dispersion_scale, self.r0_pow6, self.rcut)
        tail = -2*math.pi*dispersion_scale*b6.double().sum().square()/(3*volume*self.rcut**3)
        return (energy+dispersion+tail).reshape(1)


def _bound_periodic_energy(term, positions, cell, q, b6, mu):
    return term.fixed_multipole_mesh(positions,cell,q,b6,mu,term.disp_s6)


def bind_periodic_mesh(term, cell):
    """Prepare all CPU mesh choices before tracing the model's forward and adjoint."""
    from types import MethodType
    term.fixed_multipole_mesh = PeriodicMultipoleMesh(term,cell)
    term._periodic_single_system = MethodType(_bound_periodic_energy,term)
