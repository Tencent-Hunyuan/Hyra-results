module

public import HYM034.Foundation.Proofs.EllipseFourierFrame

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

theorem ellipse_strip_gap :
    ∃ s g : ℝ, 0 < s ∧ 0 < g ∧ ∀ r : ℝ,
      g * r ^ 2 ≤ ellipseTangentMean r -
        fourierNorm s (tangentSquareRemainder (ellipseTangentMean r)
          (fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r))
          (fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r))) := by
  let a : ℝ := 12 * Real.pi ^ 2 / gamma ^ 2
  let b : ℝ := Real.pi ^ 2 * (5 / gamma ^ 2 + 1)
  have hg : 0 < gamma ^ 2 := sq_pos_of_pos gamma_pos
  have hg7 : gamma ^ 2 < 7 := by
    rw [gamma_sq]
    nlinarith [Real.sqrt_nonneg (7 : ℝ), sqrt_seven_sq]
  have hba : b < a := by
    dsimp [a,b]
    apply (lt_div_iff₀ hg).2
    have he : (5 / gamma ^ 2 + 1) * gamma ^ 2 = 5 + gamma ^ 2 := by
      field_simp [ne_of_gt gamma_pos]
    rw [mul_assoc, he]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  have hc : ContinuousAt (fun s : ℝ => b * Real.exp (2*s)) 0 := by fun_prop
  have he : ∀ᶠ s : ℝ in 𝓝 0, b * Real.exp (2*s) < a :=
    hc.tendsto.eventually (gt_mem_nhds (by simpa using hba))
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp he
  let s : ℝ := δ / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsδ : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    exact half_lt_self hδ
  have hgap : 0 < a - b * Real.exp (2*s) := sub_pos.mpr (hh hsδ)
  refine ⟨s, a - b * Real.exp (2*s), hs, hgap, ?_⟩
  intro r
  have hbound := ellipse_tangent_square_remainder_bound s r
  have ha : ellipseTangentMean r = a * r ^ 2 := by dsimp [a,ellipseTangentMean]; ring
  have hb : Real.pi ^ 2 * r ^ 2 * (5 / gamma ^ 2 + 1) * Real.exp (2*s) =
      b * Real.exp (2*s) * r ^ 2 := by dsimp [b]; ring
  rw [ha]
  rw [hb] at hbound
  rw [ha] at hbound
  nlinarith [hbound]

end HYM034.Foundation.Construction
