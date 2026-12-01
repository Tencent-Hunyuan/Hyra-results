module

public import HYM034.Foundation.Proofs.AutomaticReducibility
public import HYM034.Foundation.Proofs.AnalyticQuadraticRemainder

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def curveDefect (F : Plane → Plane) (K : ℝ → Plane) (ξ : ℝ) (t : ℝ) : Plane :=
  F (K t) - K (t + ξ)

def mapTaylorRemainder (F : Plane → Plane) (L : Plane →L[ℝ] Plane)
    (x h : Plane) : Plane := F (x + h) - F x - L h

theorem hasDerivAt_curveDefect {F : Plane → Plane} {K : ℝ → Plane}
    {ξ t : ℝ} {L : Plane →L[ℝ] Plane} {v w : Plane}
    (hF : HasFDerivAt F L (K t)) (hK : HasDerivAt K v t)
    (hK' : HasDerivAt K w (t + ξ)) :
    HasDerivAt (curveDefect F K ξ) (L v - w) t := by
  have hparam : HasDerivAt (fun s : ℝ => s + ξ) 1 t := by
    simpa using! (hasDerivAt_id t).add_const ξ
  have hshift := hK'.scomp t hparam
  simpa only [curveDefect, Function.comp_def, one_smul, smul_eq_mul, mul_one] using!
    (hF.comp_hasDerivAt t hK).sub hshift

/-- The first column error in the moving symplectic frame is precisely the
actual derivative of the invariance defect. -/
theorem reducedError_eq_curveDefect_deriv {F : Plane → Plane} {K : ℝ → Plane}
    {ξ t : ℝ} {L : Plane →L[ℝ] Plane} {v w : Plane}
    (hF : HasFDerivAt F L (K t)) (hK : HasDerivAt K v t)
    (hK' : HasDerivAt K w (t + ξ)) :
    reducedError L v w = frameCoordinates w (deriv (curveDefect F K ξ) t) := by
  rw [(hasDerivAt_curveDefect hF hK hK').deriv]
  rfl

theorem analytic_mapTaylorRemainder {F : Plane → Plane} {x : Plane}
    {L : Plane →L[ℝ] Plane} (hF : AnalyticAt ℝ F x) (hd : HasFDerivAt F L x) :
    (mapTaylorRemainder F L x) =O[𝓝 (0 : Plane)] (fun h => ‖h‖ ^ 2) := by
  have ha : AnalyticAt ℝ (fun h : Plane => F (x + h)) 0 := by
    exact hF.fun_comp_of_eq (by fun_prop) (by simp)
  have hh : HasFDerivAt (fun h : Plane => F (x + h)) L 0 := by
    have hp : HasFDerivAt (fun h : Plane => x + h) (ContinuousLinearMap.id ℝ Plane) 0 := by
      simpa using! (hasFDerivAt_id (𝕜 := ℝ) (0 : Plane)).const_add x
    have hd' : HasFDerivAt F L (x + (0 : Plane)) := by simpa using hd
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using! hd'.comp 0 hp
  simpa only [mapTaylorRemainder, add_zero] using! analytic_quadratic_remainder ha hh

theorem curveDefect_correction (F : Plane → Plane) (K U : ℝ → Plane)
    (ξ t : ℝ) (L : Plane →L[ℝ] Plane) :
    curveDefect F (fun s => K s + U s) ξ t =
      curveDefect F K ξ t + (L (U t) - U (t + ξ)) +
        mapTaylorRemainder F L (K t) (U t) := by
  unfold curveDefect mapTaylorRemainder
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> abel

end HYM034.Foundation.Construction
