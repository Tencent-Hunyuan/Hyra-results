module

public import HYM034.Foundation.Proofs.CurveAction
public import HYM034.Foundation.Proofs.CurveLinearization

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

theorem periodic_velocity {K V : ℝ → Plane} (hK : Function.Periodic K 1)
    (hderiv : ∀ t, HasDerivAt K (V t) t) : Function.Periodic V 1 := by
  intro t
  have hp : HasDerivAt (fun s : ℝ => K (s + 1)) (V (t + 1)) t := by
    simpa using! (hderiv (t + 1)).scomp t ((hasDerivAt_id t).add_const 1)
  have he : (fun s : ℝ => K (s + 1)) = K := funext hK
  rw [he] at hp
  exact hp.unique (hderiv t)

theorem curveDefect_periodic (F : Plane → Plane) {K : ℝ → Plane}
    (hK : Function.Periodic K 1) (ξ : ℝ) : Function.Periodic (curveDefect F K ξ) 1 := by
  intro t
  simp only [curveDefect]
  rw [hK t, show t + 1 + ξ = (t + ξ) + 1 by ring, hK (t + ξ)]

/-- Exactness makes the normal-component average quadratic in the actual
invariance defect and its derivative. This supplies the solvability estimate
which cannot be replaced by an assumption that the average vanishes. -/
theorem normal_obstruction_quadratic {F : Plane → Plane} {P : Plane → ℝ}
    {K V : ℝ → Plane} {L : ℝ → Plane →L[ℝ] Plane} (ξ : ℝ)
    (hK : Function.Periodic K 1) (hderiv : ∀ t, HasDerivAt K (V t) t)
    (hV : Continuous V) (hLV : Continuous (fun t => L t (V t)))
    (hF : ∀ t, HasFDerivAt F (L t) (K t))
    (hP : ∀ t, HasLiouvillePrimitiveAt F (L t) P (K t)) :
    (∫ t in (0 : ℝ)..1, areaForm (V (t + ξ)) (curveDefect F K ξ t)) =
      -curveAction (curveDefect F K ξ) (fun t => L t (V t) - V (t + ξ)) := by
  have hVp := periodic_velocity hK hderiv
  have hcK : Continuous K := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hcFK : Continuous (fun t => F (K t)) := continuous_iff_continuousAt.mpr fun t =>
    ((hF t).comp_hasDerivAt t (hderiv t)).continuousAt
  have hKs : ∀ t, HasDerivAt (fun s => K (s + ξ)) (V (t + ξ)) t := by
    intro t
    simpa using! (hderiv (t + ξ)).scomp t ((hasDerivAt_id t).add_const ξ)
  have hE : ∀ t, HasDerivAt (curveDefect F K ξ) (L t (V t) - V (t + ξ)) t :=
    fun t => hasDerivAt_curveDefect (hF t) (hderiv t) (hderiv (t + ξ))
  have hEc := curveDefect_periodic F hK ξ
  have hKsc : (fun t => K (t + ξ)) 1 = (fun t => K (t + ξ)) 0 := by
    simpa only [zero_add, add_comm 1 ξ] using hK ξ
  have hEc' : curveDefect F K ξ 1 = curveDefect F K ξ 0 := by simpa using hEc 0
  have hVs : Continuous (fun t => V (t + ξ)) := hV.comp (continuous_id.add continuous_const)
  have hact := curveAction_add hKs hE hKsc hEc' hVs (hLV.sub hVs)
  have hfuns : (fun t => K (t + ξ) + curveDefect F K ξ t) = (fun t => F (K t)) := by
    funext t
    simp [curveDefect]
  have hvfuns : (fun t => V (t + ξ) + (L t (V t) - V (t + ξ))) =
      (fun t => L t (V t)) := by funext t; abel
  rw [hfuns, hvfuns, curveAction_exact hderiv hP (by simpa using hK 0) hV hcFK hLV,
    curveAction_shift hK hVp ξ, sub_self] at hact
  linarith

end HYM034.Foundation.Construction
