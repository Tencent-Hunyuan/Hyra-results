import HYM080.Levels
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! Differentiating the uniquely defined inverse height of a regular spatial
profile. The only invertibility input is the ordinary vertical derivative. -/

noncomputable section

open Filter Set
open scoped Topology
namespace HYM080

/-- At a regular level, the derivative of the inverse graph is the negative
horizontal derivative followed by the inverse vertical derivative. -/
theorem levelHeight_hasStrictFDerivAt {n : ℕ} {u : Field n} {t l z : ℝ}
    {p : Transverse n} (hspace : ContDiff ℝ 1 (Function.uncurry (u t)))
    (huniq : ∀ q : Transverse n, ∃! w : ℝ, u t q w = l)
    (hz : u t p z = l) (hnez : deriv (u t p) z ≠ 0) :
    HasStrictFDerivAt (fun q => levelHeight u t q l)
      (-(fderiv ℝ (u t p) z).inverse ∘L fderiv ℝ (fun q => u t q z) p) p := by
  let F := Function.uncurry (u t)
  let A := fderiv ℝ F (p, z)
  have hd : HasStrictFDerivAt F A (p, z) := hspace.hasStrictFDerivAt one_ne_zero
  have hz' : HasFDerivAt (u t p) (A ∘L .inr ℝ (Transverse n) ℝ) z :=
    hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right p z)
  have hp' : HasFDerivAt (fun q => u t q z) (A ∘L .inl ℝ (Transverse n) ℝ) p := by
    change HasFDerivAt (F ∘ (fun q : Transverse n => (q, z))) _ p
    exact hd.hasFDerivAt.comp p (hasFDerivAt_prodMk_left p z)
  have hi : (A ∘L .inr ℝ (Transverse n) ℝ).IsInvertible :=
    ⟨_, (hz'.differentiableAt.hasDerivAt.hasFDerivAt_equiv hnez).unique hz'⟩
  let ψ := hd.implicitFunctionOfProdDomain hi
  have heq : ψ =ᶠ[𝓝 p] fun q => levelHeight u t q l := by
    filter_upwards [hd.eventually_apply_implicitFunctionOfProdDomain hi] with q hq
    exact (huniq q).unique (hq.trans hz) (levelHeight_spec (huniq q).exists)
  rw [hz'.fderiv, hp'.fderiv]
  exact (hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).congr_of_eventuallyEq heq

/-- Pointwise slope formula in a transverse direction. -/
theorem levelHeight_fderiv_apply {n : ℕ} {u : Field n} {t l z : ℝ}
    {p : Transverse n} (hspace : ContDiff ℝ 1 (Function.uncurry (u t)))
    (huniq : ∀ q : Transverse n, ∃! w : ℝ, u t q w = l)
    (hz : u t p z = l) (hnez : deriv (u t p) z ≠ 0) (v : Transverse n) :
    fderiv ℝ (fun q => levelHeight u t q l) p v =
      -(fderiv ℝ (fun q => u t q z) p v) / deriv (u t p) z := by
  have hd := (levelHeight_hasStrictFDerivAt hspace huniq hz hnez).hasFDerivAt.fderiv
  have hvert : DifferentiableAt ℝ (u t p) z :=
    (hspace.differentiable one_ne_zero (p, z)).comp z
      (hasFDerivAt_prodMk_right p z).differentiableAt
  have hi : (fderiv ℝ (u t p) z).IsInvertible :=
    ⟨_, (hvert.hasDerivAt.hasFDerivAt_equiv hnez).fderiv.symm⟩
  rw [hd]
  change -(fderiv ℝ (u t p) z).inverse (fderiv ℝ (fun q => u t q z) p v) =
    -(fderiv ℝ (fun q => u t q z) p v) / deriv (u t p) z
  rw [neg_div, neg_inj, hi.inverse_apply_eq, fderiv_eq_deriv_mul]
  field_simp

/-- Positive-time spatial C¹ regularity, strict negativity of the vertical
derivative, and the two vertical limits imply every part of `RegularLevels`. -/
theorem regularLevels_of_spatial_contDiff {n : ℕ} {u : Field n}
    (hspace : ∀ t : ℝ, 0 < t → ContDiff ℝ 1 (Function.uncurry (u t)))
    (hneg : ∀ t : ℝ, 0 < t → ∀ (p : Transverse n) (z : ℝ), deriv (u t p) z < 0)
    (hleft : ∀ t : ℝ, 0 < t → ∀ p : Transverse n, Tendsto (u t p) atBot (𝓝 1))
    (hright : ∀ t : ℝ, 0 < t → ∀ p : Transverse n, Tendsto (u t p) atTop (𝓝 0)) :
    RegularLevels u := by
  have hlevels : ∀ t : ℝ, 0 < t → ∀ p : Transverse n, ∀ l ∈ Ioo (0 : ℝ) 1,
      ∃! z, u t p z = l := by
    intro t ht p l hl
    have hc : Continuous (u t p) :=
      (hspace t ht).continuous.comp (continuous_const.prodMk continuous_id)
    exact unique_level_of_vertical_limits hc (strictAnti_of_deriv_neg (hneg t ht p))
      (hleft t ht p) (hright t ht p) hl
  refine ⟨hlevels, ?_, ?_⟩
  · intro t ht l hl p
    let z := levelHeight u t p l
    have hz : u t p z = l := levelHeight_spec (hlevels t ht p l hl).exists
    exact (levelHeight_hasStrictFDerivAt (hspace t ht) (fun q => hlevels t ht q l hl)
      hz (hneg t ht p z).ne).hasFDerivAt.differentiableAt
  · intro t ht z p
    change DifferentiableAt ℝ (Function.uncurry (u t) ∘ (fun q : Transverse n => (q, z))) p
    exact ((hspace t ht).differentiable one_ne_zero (p, z)).comp p
      (hasFDerivAt_prodMk_left p z).differentiableAt

end HYM080
