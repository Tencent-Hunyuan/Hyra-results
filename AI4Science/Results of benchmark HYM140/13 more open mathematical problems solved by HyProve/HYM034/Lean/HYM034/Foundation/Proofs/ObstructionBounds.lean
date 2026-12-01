module

public import HYM034.Foundation.Proofs.CurveObstruction

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem abs_curveAction_le {E W : ℝ → Plane} {ε η : ℝ}
    (hE : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖E t‖ ≤ ε)
    (hW : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖W t‖ ≤ η) :
    |curveAction E W| ≤ ε * η := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun t => (E t).2 * (W t).1)
    (C := ε * η) (fun t ht => by
      rw [norm_mul]
      exact mul_le_mul ((norm_snd_le (E t)).trans (hE t ht))
        ((norm_fst_le (W t)).trans (hW t ht)) (norm_nonneg _) (le_trans (norm_nonneg _) (hE t ht)))
  simpa only [curveAction, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

theorem frameCoordinates_snd (v w : Plane) :
    (frameCoordinates v w).2 = areaForm v w := by
  simp [frameCoordinates, fstL, sndL, areaForm]
  ring

/-- The actual average of the normal error is at most the product of the
error and derivative-error bounds. -/
theorem normal_obstruction_bound {F : Plane → Plane} {P : Plane → ℝ}
    {K V : ℝ → Plane} {L : ℝ → Plane →L[ℝ] Plane} (ξ : ℝ)
    (hK : Function.Periodic K 1) (hderiv : ∀ t, HasDerivAt K (V t) t)
    (hV : Continuous V) (hLV : Continuous (fun t => L t (V t)))
    (hF : ∀ t, HasFDerivAt F (L t) (K t))
    (hP : ∀ t, HasLiouvillePrimitiveAt F (L t) P (K t))
    {ε η : ℝ}
    (hE : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖curveDefect F K ξ t‖ ≤ ε)
    (hDE : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖L t (V t) - V (t + ξ)‖ ≤ η) :
    |∫ t in (0 : ℝ)..1, (frameCoordinates (V (t + ξ)) (curveDefect F K ξ t)).2| ≤ ε * η := by
  simp_rw [frameCoordinates_snd]
  rw [normal_obstruction_quadratic ξ hK hderiv hV hLV hF hP, abs_neg]
  exact abs_curveAction_le hE hDE

end HYM034.Foundation.Construction
