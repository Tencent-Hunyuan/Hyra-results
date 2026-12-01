module

public import HYM034.Foundation.Proofs.AnalyticDerivativeOrder

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- A homogeneous function cannot vanish to strictly higher order unless it
vanishes identically. No polynomial representation is assumed here. -/
theorem homogeneous_eq_zero_of_higher_order
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {n : ℕ}
    (hh : ∀ (t : ℝ) x, h (t • x) = t ^ n • h x)
    (ho : h =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (n + 1))) (x : E) : h x = 0 := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have hL : Tendsto L (𝓝 0) (𝓝 (0 : E)) := by
    simpa only [ContinuousAt, map_zero] using L.continuous.continuousAt (x := 0)
  have hb := (ho.comp_tendsto hL).trans ((L.isBigO_id (𝓝 0)).norm_left.norm_right.pow (n + 1))
  let p : ℝ [×n]→L[ℝ] F := ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (h x)
  have hp : (fun t : ℝ => p (fun _ => t))
      =O[𝓝 0] (fun t => ‖t‖ ^ (n + 1)) := by
    simpa [Function.comp_def, L, p, hh] using hb
  simpa [p] using hp.continuousMultilinearMap_apply_eq_zero (1 : ℝ)

/-- Differentiation of a homogeneous differentiable map at a nonzero scalar.
The exponent is written as `n+1` to avoid any truncated subtraction. -/
theorem homogeneous_fderiv_smul
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {n : ℕ}
    (hd : Differentiable ℝ h)
    (hh : ∀ (t : ℝ) x, h (t • x) = t ^ (n + 1) • h x)
    {t : ℝ} (ht : t ≠ 0) (x : E) :
    fderiv ℝ h (t • x) = t ^ n • fderiv ℝ h x := by
  have h₁ := (hd (t • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
  have h₂ := (hd x).hasFDerivAt.const_smul (t ^ (n + 1))
  have he : (fun y : E => h (t • y)) = fun y => t ^ (n + 1) • h y := funext (hh t)
  have h₂' : HasFDerivAt (fun y : E => h (t • y))
      (t ^ (n + 1) • fderiv ℝ h x) x := by
    rw [he]
    exact h₂
  have hc : t • fderiv ℝ h (t • x) = t ^ (n + 1) • fderiv ℝ h x := by
    have hu := h₁.unique h₂'
    simpa only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] using hu
  apply (smul_right_injective (M := E →L[ℝ] F) ht)
  change t • fderiv ℝ h (t • x) = t • (t ^ n • fderiv ℝ h x)
  rw [hc, smul_smul, pow_succ']

/-- Euler's identity for an actually differentiable homogeneous map. -/
theorem homogeneous_euler_identity
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {n : ℕ} {x : E}
    (hd : DifferentiableAt ℝ h x)
    (hh : ∀ (t : ℝ) x, h (t • x) = t ^ n • h x) :
    fderiv ℝ h x x = (n : ℝ) • h x := by
  have h₁ : HasDerivAt (fun t : ℝ => h (t • x)) (fderiv ℝ h x x) 1 := by
    have hg := (hasDerivAt_id (1 : ℝ)).smul_const x
    have hh₁ : HasFDerivAt h (fderiv ℝ h x) ((1 : ℝ) • x) := by
      simpa only [one_smul] using hd.hasFDerivAt
    simpa only [one_smul, Function.comp_def, id_eq] using hh₁.comp_hasDerivAt 1 hg
  have h₂ := ((hasDerivAt_id (1 : ℝ)).pow n).smul_const (h x)
  have he : (fun t : ℝ => h (t • x)) = fun t => t ^ n • h x := funext (fun t => hh t x)
  rw [he] at h₁
  simpa only [id_eq, one_pow, mul_one] using h₁.unique h₂

end HYM034.Foundation.Construction
