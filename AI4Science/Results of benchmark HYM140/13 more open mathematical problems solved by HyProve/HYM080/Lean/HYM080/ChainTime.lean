import HYM080.Statement
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Time differentiation on positive strips and the vertical chain rule for
the two-point comparison. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval
namespace HYM080

/-- A continuous right-hand time derivative identifies the ordinary time derivative. -/
theorem hasDerivAt_of_positive_time_right {v g : ℝ → ℝ}
    (hv : ContinuousOn v (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hr : ∀ s : ℝ, 0 < s → HasDerivWithinAt v (g s) (Ioi s) s)
    {t : ℝ} (ht : 0 < t) : HasDerivAt v (g t) t := by
  let a := t / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have hint {y : ℝ} (hy : a ≤ y) : IntervalIntegrable g volume a y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hy]
    apply hg.mono
    intro x hx
    exact ha.trans_le hx.1
  have hnear : 𝓝[Ioi (0 : ℝ)] t = 𝓝 t := nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds ht)
  have hm : StronglyMeasurableAtFilter g (𝓝 t) volume := by
    rw [← hnear]
    exact hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t
  have hd := (intervalIntegral.integral_hasDerivAt_right (hint hat.le) hm
    (hg.continuousAt (Ioi_mem_nhds ht))).const_add (v a)
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hat] with y hy
  have haya : a < y := hy
  have hcc : Icc a y ⊆ Ioi (0 : ℝ) := fun _ hz => ha.trans_le hz.1
  have eqi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le haya.le (hv.mono hcc)
    (fun x hx => hr x (ha.trans hx.1)) (hint haya.le)
  rw [eqi]
  ring

/-- Combine continuous time and space derivatives on the positive-time half-space. -/
theorem spacetime_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v a : ℝ → E → ℝ} {b : ℝ → E → E →L[ℝ] ℝ}
    (htime : ∀ t : ℝ, 0 < t → ∀ x, HasDerivAt (fun s => v s x) (a t x) t)
    (hspace : ∀ t : ℝ, 0 < t → ∀ x, HasFDerivAt (v t) (b t x) x)
    (htcont : ContinuousOn (Function.uncurry a) (Ioi 0 ×ˢ (univ : Set E)))
    (hscont : ContinuousOn (Function.uncurry b) (Ioi 0 ×ˢ (univ : Set E)))
    {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (Function.uncurry v)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (a t x)).coprod (b t x)) (t,x) := by
  have lopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set E)) := isOpen_Ioi.prod isOpen_univ
  have hset : Ioi (0 : ℝ) ×ˢ (univ : Set E) ∈ 𝓝 (t,x) := lopen.mem_nhds ⟨ht,trivial⟩
  have ca := htcont.continuousAt hset
  have cb := hscont.continuousAt hset
  refine (hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t,x)) (f := v)
    (f₁ := fun s y => (1 : ℝ →L[ℝ] ℝ).smulRight (a s y)) (f₂ := b)
    ?_ ?_ ?_ ?_).hasFDerivAt
  · filter_upwards [hset] with y hy
    exact (htime y.1 hy.1 y.2).hasFDerivAt
  · filter_upwards [hset] with y hy
    exact hspace y.1 hy.1 y.2
  · exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ) (1 : ℝ →L[ℝ] ℝ)).continuous.continuousAt.comp ca
  · exact cb

/-- Differentiate the upper solution along a moving vertical height, holding
its horizontal argument fixed; the lower point stays fixed in space. -/
theorem twoPoint_time_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ → E × ℝ → ℝ} {p q : E} {z t : ℝ} {φ : ℝ → ℝ} {φt uqt upt : ℝ}
    {dq dp : (E × ℝ) →L[ℝ] ℝ}
    (huq : HasFDerivAt (Function.uncurry U)
      (((1 : ℝ →L[ℝ] ℝ).smulRight uqt).coprod dq) (t,(q,z+φ t)))
    (hup : HasFDerivAt (Function.uncurry U)
      (((1 : ℝ →L[ℝ] ℝ).smulRight upt).coprod dp) (t,(p,z)))
    (hφ : HasDerivAt φ φt t) :
    HasDerivAt (fun s => U s (q,z+φ s) - U s (p,z))
      (uqt - upt + φt * dq (0,1)) t := by
  have hpath : HasDerivAt (fun s : ℝ => (s,(q,z+φ s))) (1,(0,φt)) t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_const t q).prodMk (hφ.const_add z))
  have hfixed : HasDerivAt (fun s : ℝ => (s,(p,z))) (1,(0,0)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (p,z))
  have hu := (huq.comp_hasDerivAt t hpath).sub (hup.comp_hasDerivAt t hfixed)
  have hd : dq (0,φt) = φt * dq (0,1) := by
    have hx : (0,φt) = φt • ((0,1) : E×ℝ) := by ext <;> simp
    rw [hx, map_smul, smul_eq_mul]
  have hcoeff :
      (((1 : ℝ →L[ℝ] ℝ).smulRight uqt).coprod dq) (1,(0,φt)) -
      (((1 : ℝ →L[ℝ] ℝ).smulRight upt).coprod dp) (1,(0,0)) =
        uqt - upt + φt * dq (0,1) := by
    change 1 * uqt + dq (0,φt) - (1 * upt + dp 0) = _
    rw [hd, map_zero]
    ring
  exact hcoeff ▸ hu

end HYM080
