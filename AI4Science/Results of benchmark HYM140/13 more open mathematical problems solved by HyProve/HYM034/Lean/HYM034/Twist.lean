module

public import HYM034.Jets
public import HYM034.Foundation.Proofs.CubicPolynomials

@[expose] public section

/-! Rescaling by (α+1)/2 makes the weighted and ordinary maps have the
same quadratic jet. Their cubic jets differ by one explicit homogeneous
polynomial. This allows the ordinary map's symplectic quadratic normalizer
to be used for every positive order. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.Weighted

def scaled (α : ℝ) (x : Plane) : Plane :=
  quadraticCoeff α • dynamics α ((quadraticCoeff α)⁻¹ • x)

def cubicChange (α : ℝ) := cubicCoeff α / (quadraticCoeff α)^2 - 1
def cubicDirection (x : Plane) : Plane := (3*w x^3/2 - ell x^3, -(w x^3/2))

theorem scaled_jet_difference {α : ℝ} (hα : 0 < α) (x : Plane) :
    quadraticCoeff α • cubicJet α ((quadraticCoeff α)⁻¹ • x) - realJet3 x =
      cubicChange α • cubicDirection x := by
  have ha : quadraticCoeff α ≠ 0 := by unfold quadraticCoeff; positivity
  apply Prod.ext <;> simp [cubicJet, realJet3, jetQ, jetU, cubicChange, cubicDirection, w, ell]
      <;> field_simp <;> ring

theorem scaled_map_difference {α : ℝ} (hα : 0 < α) :
    (fun x => scaled α x - localT x - cubicChange α • cubicDirection x)
      =O[𝓝 (0 : Plane)] (fun x => ‖x‖^4) := by
  let a := quadraticCoeff α
  let L := a⁻¹ • ContinuousLinearMap.id ℝ Plane
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto (0:Plane)
  have ho := (L.isBigO_comp (fun x : Plane => x) (𝓝 0)).norm_left.norm_right
  have h := (((dynamics_cubic_error hα).comp_tendsto ht).trans (ho.pow 4)).const_smul_left a
  convert h.sub localT_realJet3_error using 1
  funext x
  simp only [Function.comp_apply, Pi.smul_apply, scaled, L,
    smul_apply, ContinuousLinearMap.id_apply, a, smul_sub,
    ← scaled_jet_difference hα x]
  abel

def c30 : ℂ := (19*(Real.sqrt 7 : ℂ) + Complex.I)/56
def c21 : ℂ := -9*((Real.sqrt 7 : ℂ) + 3*Complex.I)/14
def c12 : ℂ := (-3*(Real.sqrt 7 : ℂ) + 75*Complex.I)/28
def c03 : ℂ := (71*(Real.sqrt 7 : ℂ) - 123*Complex.I)/224

theorem cubicDirection_complex (z : ℂ) :
    complexCoords (cubicDirection (complexCoords.symm z)) = complexCubic c30 c21 c12 c03 z := by
  have hg := gamma_pos.ne'
  have hinv : gamma⁻¹ = gamma^3/7 := by
    field_simp
    linear_combination -gamma_fourth
  have h5 : gamma^5 = 7*gamma := by rw [pow_succ, gamma_fourth]
  have h6 : gamma^6 = 7*gamma^2 := by rw [pow_succ gamma 5, h5]; ring
  have h9 : gamma^9 = 49*gamma := by rw [pow_succ, gamma_eight]
  have h10 : gamma^10 = 49*gamma^2 := by rw [pow_succ gamma 9, h9]; ring
  have h12 : gamma^12 = 343 := by rw [pow_add gamma 8 4, gamma_eight,gamma_fourth]; norm_num
  apply Complex.ext
  all_goals
    simp only [complexCoords_apply,complexCoords_symm_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    norm_num [theta,thetaInv,cubicDirection,w,ell,complexCubic,c30,c21,c12,c03,
      Complex.mul_re,Complex.mul_im,pow_succ]
    simp only [div_eq_mul_inv,hinv,← gamma_sq]
    ring_nf
    try simp only [hinv]
    ring_nf
    simp only [h12,h10,gamma_eight,h6,gamma_fourth]
    ring

def complexDynamics (α : ℝ) (z : ℂ) := complexCoords (scaled α (complexCoords.symm z))
def cubicPerturbation (α : ℝ) (z : ℂ) := (cubicChange α : ℂ) * complexCubic c30 c21 c12 c03 z

theorem complex_map_difference {α : ℝ} (hα : 0 < α) :
    (fun z => complexDynamics α z - complexF z - cubicPerturbation α z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖^4) := by
  let e := complexCoords
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa using e.symm.continuous.tendsto (0:ℂ)
  have ho := (e.symm.isBigO_comp (fun z : ℂ => z) (𝓝 0)).norm_left.norm_right
  have hh := ((scaled_map_difference hα).comp_tendsto ht).trans (ho.pow 4)
  have h := (e.isBigO_comp _ (𝓝 (0:ℂ))).trans hh
  convert h using 1
  funext z
  simp only [complexDynamics,complexF,cubicPerturbation,Function.comp_apply,e,map_sub,map_smul,
    cubicDirection_complex,Complex.real_smul]

theorem weighted_resonance {α : ℝ} (hα : 0 < α) :
    betaComputed + (cubicChange α : ℂ)*c21 =
      multiplier * (((HYM034.twist α / (quadraticCoeff α)^2 : ℝ) : ℂ) * Complex.I) := by
  have ha : quadraticCoeff α ≠ 0 := by unfold quadraticCoeff; positivity
  have he : c21 = multiplier * (-(18/7 : ℂ) * Complex.I) := by
    apply Complex.ext
    all_goals norm_num [c21,multiplier,Complex.mul_im,Complex.mul_re]
    all_goals ring
  rw [betaComputed_eq_beta,beta_eq_mul_twist,he]
  have ht : 81/35 - cubicChange α * (18/7) = HYM034.twist α/(quadraticCoeff α)^2 := by
    simp only [cubicChange, cubicCoeff, HYM034.twist, quadraticCoeff]
    have hh : α+1 ≠ 0 := by positivity
    field_simp
    ring
  rw [← ht]
  push_cast
  ring

end HYM034.Weighted
