module

public import HYM034.Foundation.Proofs.CurveLinearTransform

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace HYM034.Foundation.Construction

/-- The normalized genuine invariant curves are arbitrarily close to the unit
circle in C2. Both the size and the error tolerance are freely prescribed. -/
theorem normalized_invariant_curves (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ (r ξ : ℝ) (f : ℝ → Plane),
      0 < r ∧ r < η ∧ ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
      (∀ x, localT (f x)=f (x+ξ)) ∧
      ∀ n ≤ 2, ∀ t, ‖iteratedDeriv n (fun s => normalizeCurve r f s-circlePoint 1 s) t‖ ≤ ε := by
  obtain ⟨s,C,hs,hC,hfamily⟩ := actual_smooth_invariant_curves
  let D := fun j => fourierDerivativeBound j (s/2)
  have hD (j : ℕ) : 0 ≤ D j := by dsimp [D,fourierDerivativeBound]; positivity
  let E := C*(1+D 0+D 1+D 2)
  have hE : 0 < E := mul_pos hC (by linarith [hD 0,hD 1,hD 2])
  have hbound (j : ℕ) (hj : j ≤ 2) : D j*C ≤ E := by
    interval_cases j <;> dsimp [E] <;> nlinarith [hD 0,hD 1,hD 2]
  let K := ‖thetaEquiv.toContinuousLinearMap‖*E
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let δ := min η (ε/(K+1))
  have hδ : 0 < δ := lt_min hη (by positivity)
  obtain ⟨r,ξ,f,hr,hrδ,hf,hper,hinv,hclose⟩ := hfamily δ hδ
  refine ⟨r,ξ,f,hr,hrδ.trans_le (min_le_left _ _),hf,hper,hinv,?_⟩
  intro j hj t
  have hsmall : K*r ≤ ε := by
    have hh := (lt_div_iff₀ (by positivity : 0 < K+1)).mp
      (hrδ.trans_le (min_le_right _ _))
    nlinarith
  have hb (u : ℝ) : ‖iteratedDeriv j (fun x => f x-thetaEquiv.symm (circlePoint r x)) u‖ ≤ E*r^2 :=
    (hclose j u).trans (mul_le_mul_of_nonneg_right (hbound j hj) (sq_nonneg r))
  exact (normalized_error_bound hr hf hE.le hb t).trans hsmall

end HYM034.Foundation.Construction
