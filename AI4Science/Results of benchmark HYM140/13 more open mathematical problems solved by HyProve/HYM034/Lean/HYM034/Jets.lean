module

public import Mathlib.Analysis.Analytic.Binomial
public import HYM034.Shears
public import HYM034.Foundation.Proofs.AnalyticLeading
public import HYM034.Foundation.Proofs.ThirdOrderComposition

@[expose] public section

/-! Cubic expansion of the weighted map at its elliptic fixed point. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.Weighted

def quadraticCoeff (α : ℝ) := (α + 1) / 2
def cubicCoeff (α : ℝ) := (α + 1) * (2 * α + 1) / 6

private theorem binomial_partial_four (p t : ℝ) :
    (binomialSeries ℝ p).partialSum 4 t =
      1 + p * t + (p * (p-1)/2) * t^2 + (p * (p-1) * (p-2)/6) * t^3 := by
  have h2 : (2 : Polynomial ℤ).smeval p = 2 := by
    rw [show (2 : Polynomial ℤ) = 1+1 by norm_num, Polynomial.smeval_add]
    norm_num
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, binomialSeries,
    FormalMultilinearSeries.coeff_ofScalars,
    Ring.choose_eq_smul, descPochhammer_succ_right, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Nat.factorial, h2]
  ring

theorem displacement_cubic_error {α : ℝ} (hα : 0 < α) :
    (fun t => displacement α t - (t - quadraticCoeff α * t^2 + cubicCoeff α * t^3))
      =O[𝓝 (0 : ℝ)] (fun t => ‖t‖^4) := by
  let f := fun t : ℝ => α*t
  have ht : Tendsto f (𝓝 0) (𝓝 0) := by
    have h : Continuous f := continuous_const.mul continuous_id
    simpa [f] using h.tendsto 0
  have hbound : f =O[𝓝 (0:ℝ)] (fun t => ‖t‖) :=
    ((isBigO_refl (fun t : ℝ => t) (𝓝 0)).norm_right).const_mul_left α
  have hp := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := -α⁻¹)).isBigO_sub_partialSum_pow 4
  have h := ((hp.comp_tendsto ht).trans (hbound.norm_left.pow 4)).neg_left
  convert h using 1
  funext t
  simp only [Function.comp_apply, f, zero_add, displacement, binomial_partial_four,
    quadraticCoeff, cubicCoeff]
  field_simp
  ring

def action (α : ℝ) (x : Plane) : ℝ := w x - (x.1 + displacement α (w x)) / 2

theorem dynamics_formula (α : ℝ) (x : Plane) :
    dynamics α x =
      (x.1 + displacement α (w x) - displacement α (action α x), action α x) := by
  ext <;> simp [dynamics,secondChartInv,secondChart,firstShear,xShear,yShear,
    w,action,sub_eq_add_neg]

def cubicJet (α : ℝ) (x : Plane) : Plane :=
  let a := quadraticCoeff α
  let b := cubicCoeff α
  (x.1 + x.2/2 + a*(ell x^2 - 3*w x^2/2) +
      b*(3*w x^3/2 - ell x^3) + a^2*ell x*w x^2,
   ell x + a*w x^2/2 - b*w x^3/2)

private theorem action_error {α : ℝ} (hα : 0 < α) :
    (fun x : Plane => action α x - (ell x + quadraticCoeff α * w x^2/2 - cubicCoeff α * w x^3/2))
      =O[𝓝 0] (fun x => ‖x‖^4) := by
  have ht : Tendsto w (𝓝 0) (𝓝 0) := by
    have hw : Continuous w := continuous_snd.sub continuous_fst
    simpa [w] using hw.tendsto (0 : Plane)
  have hd := ((displacement_cubic_error hα).comp_tendsto ht).trans (isBigO_w.norm_left.pow 4)
  convert hd.const_mul_left (-1/2 : ℝ) using 1
  funext x
  simp [action,ell,w]
  ring

private theorem action_order_one {α : ℝ} (hα : 0 < α) :
    action α =O[𝓝 (0 : Plane)] (fun x => ‖x‖) := by
  have he : action α = fun x => (dynamics α x).2 := by
    funext x
    rw [dynamics_formula]
  rw [he]
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := dynamics α 0)).comp (0 : Plane) (deriv_dynamics_zero hα)
  simpa [Function.comp_def] using hd.isBigO_sub.norm_right

theorem dynamics_cubic_error {α : ℝ} (hα : 0 < α) :
    (fun x => dynamics α x - cubicJet α x) =O[𝓝 (0 : Plane)] (fun x => ‖x‖^4) := by
  let a := quadraticCoeff α
  let b := cubicCoeff α
  let q := action α
  have hq1 := action_order_one hα
  have hq4 := action_error hα
  have hw3 := (isBigO_w.pow 3).const_mul_left (b/2)
  have hq3 : (fun x => q x - ell x - (a/2)*w x^2) =O[𝓝 0] (fun x => ‖x‖^3) := by
    convert (hq4.trans (norm_pow_isBigO_of_le (by decide : 3 ≤ 4))).sub hw3 using 1
    funext x
    dsimp [a,b,q]
    ring
  have hq2 : (fun x => q x - ell x) =O[𝓝 0] (fun x => ‖x‖^2) := by
    convert (hq3.trans (norm_pow_isBigO_of_le (by decide : 2 ≤ 3))).add
      ((isBigO_w.pow 2).const_mul_left (a/2)) using 1
    funext x
    ring
  have hs := product_second_order_expansion isBigO_ell isBigO_ell hq2 hq2 hq3 hq3
  have hc := triple_product_difference hq1 isBigO_ell isBigO_ell hq1 hq2 hq2 hq2
  have htq : Tendsto q (𝓝 (0:Plane)) (𝓝 0) := hq1.trans_tendsto tendsto_norm_zero
  have hdq := ((displacement_cubic_error hα).comp_tendsto htq).trans (hq1.norm_left.pow 4)
  have hdw := ((displacement_cubic_error hα).comp_tendsto
    (isBigO_w.trans_tendsto tendsto_norm_zero)).trans (isBigO_w.norm_left.pow 4)
  have hu := (((hdw.sub hdq).sub hq4).add (hs.const_mul_left a)).sub (hc.const_mul_left b)
  have hz := hu.prod_left hq4
  convert hz using 1
  funext x
  rw [dynamics_formula]
  apply Prod.ext
  all_goals dsimp [a,b,q,cubicJet,ell,w,Function.comp_def]
  all_goals ring

end HYM034.Weighted
