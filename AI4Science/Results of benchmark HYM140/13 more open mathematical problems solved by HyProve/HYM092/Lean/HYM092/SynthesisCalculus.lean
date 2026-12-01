module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic

/-! Joint regularity from continuous partial derivatives in the two real
coordinates. Used to pass from the six scalar Fourier series to C². -/

public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace HYM092.Cylinder.ModeFamily

private theorem scalar_smulRight (a : ℝ) :
    (1 : ℝ →L[ℝ] ℝ).smulRight a = a • (1 : ℝ →L[ℝ] ℝ) := by
  apply ContinuousLinearMap.ext
  intro z
  simp [mul_comm]

private theorem partial_fderiv {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {f a b : ℝ × ℝ → ℝ} (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (da : ∀ z ∈ S, HasDerivAt (fun t => f (t,z.2)) (a z) z.1)
    (db : ∀ z ∈ S, HasDerivAt (fun θ => f (z.1,θ)) (b z) z.2)
    {z : ℝ × ℝ} (hz : z ∈ S) : HasFDerivAt f
      (a z • ContinuousLinearMap.fst ℝ ℝ ℝ + b z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have nbd := hS.mem_nhds hz
  let A := fun (t θ : ℝ) => (1 : ℝ →L[ℝ] ℝ).smulRight (a (t,θ))
  let B := fun (t θ : ℝ) => (1 : ℝ →L[ℝ] ℝ).smulRight (b (t,θ))
  have hA : ContinuousAt (Function.uncurry A) z := by
    change ContinuousAt (fun v : ℝ × ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight (a v)) z
    simp only [scalar_smulRight]
    exact (ha.continuousAt nbd).smul (continuousAt_const (y := (1 : ℝ →L[ℝ] ℝ)))
  have hB : ContinuousAt (Function.uncurry B) z := by
    change ContinuousAt (fun v : ℝ × ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight (b v)) z
    simp only [scalar_smulRight]
    exact (hb.continuousAt nbd).smul (continuousAt_const (y := (1 : ℝ →L[ℝ] ℝ)))
  have h := hasStrictFDerivAt_uncurry_coprod (f := fun t θ => f (t,θ)) (f₁ := A) (f₂ := B)
    (Filter.eventually_of_mem nbd (fun x hx => (da x hx).hasFDerivAt))
    (Filter.eventually_of_mem nbd (fun x hx => (db x hx).hasFDerivAt)) hA hB
  have e : (A z.1 z.2).coprod (B z.1 z.2) =
      a z • ContinuousLinearMap.fst ℝ ℝ ℝ + b z • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro w
    simp [A,B,ContinuousLinearMap.coprod_apply,mul_comm]
  rw [← e]
  exact h.hasFDerivAt

theorem contDiffOn_of_partials {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    {f a b : ℝ × ℝ → ℝ} (n : ℕ) (ha : ContDiffOn ℝ n a S) (hb : ContDiffOn ℝ n b S)
    (da : ∀ z ∈ S, HasDerivAt (fun t => f (t,z.2)) (a z) z.1)
    (db : ∀ z ∈ S, HasDerivAt (fun θ => f (z.1,θ)) (b z) z.2) :
    ContDiffOn ℝ (n + 1 : ℕ) f S := by
  rw [Nat.cast_add, Nat.cast_one]
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS.uniqueDiffOn).2
  refine ⟨by simp, fun z => a z • ContinuousLinearMap.fst ℝ ℝ ℝ +
                             b z • ContinuousLinearMap.snd ℝ ℝ ℝ, ?_, ?_⟩
  · exact (ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)
  · intro x hx
    exact (partial_fderiv hS ha.continuousOn hb.continuousOn da db hx).hasFDerivWithinAt

end HYM092.Cylinder.ModeFamily
