module

public import HYM034.Foundation.Proofs.BirkhoffTwist
public import HYM034.Foundation.Proofs.RotationNumber

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Topology

namespace HYM034.Foundation.Construction

/-- The rotation increment in the action variable `J = r²/2`. -/
def actionFrequency (p : Polynomial ℝ) (J : ℝ) : ℝ :=
  multiplier.arg + polynomialAngle p (2 * J)

theorem hasDerivAt_actionFrequency (p : Polynomial ℝ) (J : ℝ) :
    HasDerivAt (actionFrequency p) (p.derivative.eval (2 * J) * 2) J := by
  simpa only [mul_one, actionFrequency, polynomialAngle, Function.comp_def] using!
    ((p.hasDerivAt (2 * J)).comp J ((hasDerivAt_id J).const_mul 2)).const_add multiplier.arg

theorem deriv_actionFrequency (p : Polynomial ℝ) (J : ℝ) :
    deriv (actionFrequency p) J = p.derivative.eval (2 * J) * 2 :=
  (hasDerivAt_actionFrequency p J).deriv

theorem continuous_actionFrequency (p : Polynomial ℝ) : Continuous (actionFrequency p) := by
  unfold actionFrequency polynomialAngle
  fun_prop

theorem continuous_deriv_actionFrequency (p : Polynomial ℝ) :
    Continuous (deriv (actionFrequency p)) := by
  simp only [funext (deriv_actionFrequency p)]
  fun_prop

theorem actionFrequency_at_zero {p : Polynomial ℝ} (h0 : polynomialAngle p 0 = 0) :
    actionFrequency p 0 = multiplier.arg := by
  simp only [actionFrequency, mul_zero, h0, add_zero]

theorem actionFrequency_derivative_at_zero {p : Polynomial ℝ}
    (ht : deriv (polynomialAngle p) 0 = 81 / 35) :
    deriv (actionFrequency p) 0 = 162 / 35 := by
  have hd : p.derivative.eval 0 = 81 / 35 := by
    rw [← ht]
    exact (p.hasDerivAt 0).deriv.symm
  rw [deriv_actionFrequency, mul_zero, hd]
  norm_num

/-- The actual twist gives uniform lower and upper derivative bounds on an
action interval. The conclusion includes all points, including the endpoints. -/
theorem actionFrequency_local_bounds {p : Polynomial ℝ}
    (h0 : polynomialAngle p 0 = 0)
    (ht : deriv (polynomialAngle p) 0 = 81 / 35) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ J ∈ Icc 0 δ, 81 / 35 ≤ deriv (actionFrequency p) J ∧
        deriv (actionFrequency p) J ≤ 243 / 35) ∧
      StrictMonoOn (actionFrequency p) (Icc 0 δ) ∧
      (∀ J ∈ Icc 0 δ, (81 / 35) * J ≤ actionFrequency p J - multiplier.arg ∧
        actionFrequency p J - multiplier.arg ≤ (243 / 35) * J) := by
  have hder := actionFrequency_derivative_at_zero ht
  have he : ∀ᶠ J in 𝓝 (0 : ℝ),
      deriv (actionFrequency p) J ∈ Ioo (81 / 35 : ℝ) (243 / 35) :=
    (continuous_deriv_actionFrequency p).continuousAt.eventually
      (Ioo_mem_nhds (by rw [hder]; norm_num) (by rw [hder]; norm_num))
  obtain ⟨ε, hε, heε⟩ := Metric.eventually_nhds_iff.mp he
  have hb : ∀ J ∈ Icc (0 : ℝ) (ε / 2),
      (81 / 35 : ℝ) ≤ deriv (actionFrequency p) J ∧
        deriv (actionFrequency p) J ≤ 243 / 35 := by
    intro J hJ
    have hh : dist J 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hJ.1]
      linarith [hJ.2]
    exact ⟨(heε hh).1.le, (heε hh).2.le⟩
  have hm : StrictMonoOn (actionFrequency p) (Icc (0 : ℝ) (ε / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_actionFrequency p).continuousOn
      (fun J hJ => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 81 / 35)
        (hb J (interior_subset hJ)).1)
  refine ⟨ε / 2, by positivity, hb, hm, ?_⟩
  intro J hJ
  have hz : (0 : ℝ) ∈ Icc 0 (ε / 2) := ⟨le_rfl, by positivity⟩
  have hd : DifferentiableOn ℝ (actionFrequency p) (interior (Icc 0 (ε / 2))) :=
    fun J _ => (hasDerivAt_actionFrequency p J).differentiableAt.differentiableWithinAt
  have hlo := (convex_Icc (0 : ℝ) (ε / 2)).mul_sub_le_image_sub_of_le_deriv
    (continuous_actionFrequency p).continuousOn hd
    (fun J hJ => (hb J (interior_subset hJ)).1) 0 hz J hJ hJ.1
  have hhi := (convex_Icc (0 : ℝ) (ε / 2)).image_sub_le_mul_sub_of_deriv_le
    (continuous_actionFrequency p).continuousOn hd
    (fun J hJ => (hb J (interior_subset hJ)).2) 0 hz J hJ hJ.1
  simpa only [sub_zero, actionFrequency_at_zero h0] using And.intro hlo hhi

/-- Every sufficiently small positive increment of the linear rotation has a
unique positive action. No Diophantine or invariant-curve conclusion is assumed. -/
theorem actionFrequency_small_positive_preimages {p : Polynomial ℝ}
    (h0 : polynomialAngle p 0 = 0)
    (ht : deriv (polynomialAngle p) 0 = 81 / 35) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < (81 / 35) * δ →
      ∃! J : ℝ, J ∈ Ioo 0 δ ∧ actionFrequency p J = multiplier.arg + e ∧
        (81 / 35) * J ≤ e ∧ e ≤ (243 / 35) * J := by
  obtain ⟨δ, hδ, _, hm, hb⟩ := actionFrequency_local_bounds h0 ht
  refine ⟨δ, hδ, ?_⟩
  intro e he heδ
  have hδδ : δ ∈ Icc (0 : ℝ) δ := ⟨hδ.le, le_rfl⟩
  have hy : multiplier.arg + e ∈ Icc (actionFrequency p 0) (actionFrequency p δ) := by
    rw [actionFrequency_at_zero h0]
    constructor
    · linarith
    · linarith [(hb δ hδδ).1]
  obtain ⟨J, hJ, hJe⟩ := intermediate_value_Icc hδ.le
    (continuous_actionFrequency p).continuousOn hy
  have hJpos : 0 < J := by
    by_contra hn
    have : J = 0 := le_antisymm (le_of_not_gt hn) hJ.1
    rw [this, actionFrequency_at_zero h0] at hJe
    linarith
  have hJδ : J < δ := by
    by_contra hn
    have : J = δ := le_antisymm hJ.2 (le_of_not_gt hn)
    subst J
    linarith [(hb δ hδδ).1]
  refine ⟨J, ⟨⟨hJpos, hJδ⟩, hJe, ?_, ?_⟩, ?_⟩
  · linarith [(hb J hJ).1]
  · linarith [(hb J hJ).2]
  · intro J' hJ'
    exact hm.injOn (Ioo_subset_Icc_self hJ'.1) hJ (hJ'.2.1.trans hJe.symm)

end HYM034.Foundation.Construction
