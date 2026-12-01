module

public import HYM034.Foundation.Proofs.BinaryHomogeneous
public import HYM034.Foundation.Proofs.SymplecticLeading

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem radialHamiltonian_isBigO {h : Plane → Plane} {n : ℕ}
    (hh : h =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n)) :
    radialHamiltonian n h =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 1)) := by
  have hx := (isBigO_fst_prod' (f' := fun z : Plane => z) (l := 𝓝 0)).norm_right
  have hy := (isBigO_snd_prod' (f' := fun z : Plane => z) (l := 𝓝 0)).norm_right
  have hh₁ := (isBigO_fst_prod' (f' := h)).trans hh
  have hh₂ := (isBigO_snd_prod' (f' := h)).trans hh
  have hprod := (hy.mul hh₁).sub (hx.mul hh₂)
  convert hprod.const_mul_left (((n : ℝ) + 1)⁻¹) using 1
  · funext z
    simp only [radialHamiltonian, div_eq_mul_inv, mul_comm]
  · funext z
    simp only [pow_succ, mul_comm]

/-- Every analytic homogeneous divergence-free planar vector field of degree
at least two is realized, to its leading order, by an actual polynomial
canonical change of coordinates with a global analytic inverse. -/
theorem canonical_realization_of_homogeneous_field {h : Plane → Plane} {n : ℕ}
    (hn : 2 ≤ n) (ha : ∀ z, AnalyticAt ℝ h z)
    (hhO : h =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n))
    (hhom : ∀ (t : ℝ) z, h (t • z) = t ^ n • h z)
    (hdiv : ∀ z, planeTrace (fderiv ℝ h z) = 0) :
    ∃ f g : Plane → Plane,
      (∀ z, AnalyticAt ℝ f z) ∧ (∀ z, AnalyticAt ℝ g z) ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f ∧ f 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm f z) ∧
      (fun z => f z - z - h z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 1)) := by
  have hH : AnalyticAt ℝ (radialHamiltonian n h) 0 := by
    have h₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (h 0)).comp (ha 0)
    have h₂ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (h 0)).comp (ha 0)
    unfold radialHamiltonian
    exact (((analyticAt_snd 0).mul h₁).sub
      ((analyticAt_fst 0).mul h₂)).div analyticAt_const (by positivity)
  obtain ⟨a, he⟩ := analytic_homogeneous_binary hH (radialHamiltonian_isBigO hhO)
    (radialHamiltonian_homogeneous hhom)
  have hpoly : radialHamiltonian n h = binaryHamiltonian n a := by
    funext z
    exact he z
  have hfield : hamiltonianField (binaryHamiltonian n a) = h := by
    rw [← hpoly]
    exact radialHamiltonian_field (fun z => (ha z).differentiableAt) hhom hdiv
  simpa only [hfield] using homogeneous_hamiltonian_canonical_realization hn a

/-- The leading nonlinear term of an area-preserving analytic germ always
has a genuine canonical realization. No Hamiltonian representation is added
as an assumption; it is derived from the area condition. -/
theorem canonical_realization_of_symplectic_leading_term {F h : Plane → Plane} {n : ℕ}
    (hF : AnalyticAt ℝ F 0) (ha : ∀ z, AnalyticAt ℝ h z)
    (hω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm F z)
    (hhO : h =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2)))
    (hhom : ∀ (t : ℝ) z, h (t • z) = t ^ (n + 2) • h z)
    (he : (fun z => F z - z - h z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) :
    ∃ f g : Plane → Plane,
      (∀ z, AnalyticAt ℝ f z) ∧ (∀ z, AnalyticAt ℝ g z) ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f ∧ f 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm f z) ∧
      (fun z => f z - z - h z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3)) := by
  exact canonical_realization_of_homogeneous_field (by omega) ha hhO hhom
    (symplectic_leading_divergence_zero hF ha hω hhO hhom he)

end HYM034.Foundation.Construction
