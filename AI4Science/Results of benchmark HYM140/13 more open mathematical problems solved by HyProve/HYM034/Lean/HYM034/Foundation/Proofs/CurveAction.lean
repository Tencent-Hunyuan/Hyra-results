module

public import HYM034.Foundation.Proofs.ExactSymplectic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory

namespace HYM034.Foundation.Construction

/-- The action of a parametrized plane curve with its specified velocity,
using the same Liouville form `q ds` as the exact symplectic calculations. -/
def curveAction (K V : ℝ → Plane) : ℝ := ∫ t in (0 : ℝ)..1, (K t).2 * (V t).1

theorem curveAction_shift {K V : ℝ → Plane}
    (hK : Function.Periodic K 1) (hV : Function.Periodic V 1) (ξ : ℝ) :
    curveAction (fun t => K (t + ξ)) (fun t => V (t + ξ)) = curveAction K V := by
  have hp : Function.Periodic (fun t => (K t).2 * (V t).1) 1 := by
    intro t
    change (K (t + 1)).2 * (V (t + 1)).1 = (K t).2 * (V t).1
    rw [hK t, hV t]
  change (∫ t in (0 : ℝ)..1, (fun t => (K t).2 * (V t).1) (t + ξ)) = _
  rw [intervalIntegral.integral_comp_add_right
    (fun t => (K t).2 * (V t).1) ξ]
  simpa only [curveAction, zero_add, add_comm ξ 1] using! hp.intervalIntegral_add_eq ξ 0

/-- Exact symplectic maps preserve the action of every closed differentiable
curve on which the given primitive is defined. -/
theorem curveAction_exact {F : Plane → Plane} {P : Plane → ℝ}
    {L : ℝ → Plane →L[ℝ] Plane} {K V : ℝ → Plane}
    (hK : ∀ t, HasDerivAt K (V t) t)
    (hP : ∀ t, HasLiouvillePrimitiveAt F (L t) P (K t))
    (hclosed : K 1 = K 0) (hV : Continuous V)
    (hFK : Continuous (fun t => F (K t)))
    (hLV : Continuous (fun t => L t (V t))) :
    curveAction (fun t => F (K t)) (fun t => L t (V t)) = curveAction K V := by
  have hcK : Continuous K := continuous_iff_continuousAt.mpr fun t => (hK t).continuousAt
  have hint₁ : IntervalIntegrable (fun t => (F (K t)).2 * (L t (V t)).1) volume 0 1 :=
    (hFK.snd.mul hLV.fst).intervalIntegrable 0 1
  have hint₂ : IntervalIntegrable (fun t => (K t).2 * (V t).1) volume 0 1 :=
    (hcK.snd.mul hV.fst).intervalIntegrable 0 1
  have hd : ∀ t, HasDerivAt (fun s => P (K s))
      ((F (K t)).2 * (L t (V t)).1 - (K t).2 * (V t).1) t := by
    intro t
    simpa [HasLiouvillePrimitiveAt, liouville, fstL] using!
      (hP t).comp_hasDerivAt t (hK t)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hint₁.sub hint₂)
  rw [intervalIntegral.integral_sub hint₁ hint₂, hclosed, sub_self] at hi
  exact sub_eq_zero.mp hi

/-- The cross term in action is exactly the signed area pairing. The boundary
term vanishes because both curves are closed. -/
theorem curveAction_add {K E V W : ℝ → Plane}
    (hK : ∀ t, HasDerivAt K (V t) t) (hE : ∀ t, HasDerivAt E (W t) t)
    (hKclosed : K 1 = K 0) (hEclosed : E 1 = E 0)
    (hV : Continuous V) (hW : Continuous W) :
    curveAction (fun t => K t + E t) (fun t => V t + W t) - curveAction K V =
      (∫ t in (0 : ℝ)..1, areaForm (V t) (E t)) + curveAction E W := by
  have hcK : Continuous K := continuous_iff_continuousAt.mpr fun t => (hK t).continuousAt
  have hcE : Continuous E := continuous_iff_continuousAt.mpr fun t => (hE t).continuousAt
  have i₁ : IntervalIntegrable (fun t => (K t).2 * (V t).1) volume 0 1 :=
    (hcK.snd.mul hV.fst).intervalIntegrable 0 1
  have i₂ : IntervalIntegrable (fun t => (K t).2 * (W t).1) volume 0 1 :=
    (hcK.snd.mul hW.fst).intervalIntegrable 0 1
  have i₃ : IntervalIntegrable (fun t => (E t).2 * (V t).1) volume 0 1 :=
    (hcE.snd.mul hV.fst).intervalIntegrable 0 1
  have i₄ : IntervalIntegrable (fun t => (E t).2 * (W t).1) volume 0 1 :=
    (hcE.snd.mul hW.fst).intervalIntegrable 0 1
  have i₅ : IntervalIntegrable (fun t => (V t).2 * (E t).1) volume 0 1 :=
    (hV.snd.mul hcE.fst).intervalIntegrable 0 1
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t (_ : t ∈ Set.uIcc (0 : ℝ) 1) => (hK t).snd)
    (fun t (_ : t ∈ Set.uIcc (0 : ℝ) 1) => (hE t).fst)
    (hV.snd.intervalIntegrable 0 1) (hW.fst.intervalIntegrable 0 1)
  rw [hKclosed, hEclosed, sub_self, zero_sub] at hip
  have hexpand : curveAction (fun t => K t + E t) (fun t => V t + W t) =
      curveAction K V + (∫ t in (0 : ℝ)..1, (K t).2 * (W t).1) +
        (∫ t in (0 : ℝ)..1, (E t).2 * (V t).1) + curveAction E W := by
    unfold curveAction
    simp only [Prod.fst_add, Prod.snd_add]
    have hf : (fun t => ((K t).2 + (E t).2) * ((V t).1 + (W t).1)) =
        (fun t => ((K t).2 * (V t).1 + (K t).2 * (W t).1) +
          (E t).2 * (V t).1 + (E t).2 * (W t).1) := by funext t; ring
    rw [hf, intervalIntegral.integral_add ((i₁.add i₂).add i₃) i₄,
      intervalIntegral.integral_add (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂]
  have harea : (∫ t in (0 : ℝ)..1, areaForm (V t) (E t)) =
      (∫ t in (0 : ℝ)..1, (E t).2 * (V t).1) -
        (∫ t in (0 : ℝ)..1, (V t).2 * (E t).1) := by
    simp only [areaForm]
    have i₆ : IntervalIntegrable (fun t => (V t).1 * (E t).2) volume 0 1 :=
      (hV.fst.mul hcE.snd).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub i₆ i₅]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hexpand, harea, hip]
  ring

end HYM034.Foundation.Construction
