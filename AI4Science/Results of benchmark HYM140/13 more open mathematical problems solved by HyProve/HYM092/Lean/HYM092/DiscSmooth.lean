module

public import HYM092.DiscFields
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Smoothness of the planar fields away from the pole, including points of
the principal-argument cut. For the scalar, the other angular chart is
supplied by the half-turn symmetry of the profile. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ContDiff Topology
namespace HYM092.Disc

def punctured (P : Cylinder.LocalProfile) : Set Plane :=
  disk (exp (-P.threshold)) \ {0}

theorem isOpen_punctured (P : Cylinder.LocalProfile) : IsOpen (punctured P) :=
  (isOpen_lt Polar.continuous_radius continuous_const).sdiff isClosed_singleton

theorem contDiffAt_radius {n : WithTop ℕ∞} {p : Plane} (hp : p ≠ 0) :
    ContDiffAt ℝ n radius p := by
  change ContDiffAt ℝ n (fun p : Plane => √(p.1 ^ 2 + p.2 ^ 2)) p
  apply ContDiffAt.sqrt (by fun_prop)
  rw [← Polar.radius_sq]; exact pow_ne_zero _ (radius_pos hp).ne'

theorem contDiffAt_tau {n : WithTop ℕ∞} {p : Plane} (hp : p ≠ 0) :
    ContDiffAt ℝ n tau p :=
  ((contDiffAt_radius hp).log (radius_pos hp).ne').neg

theorem angle_smooth_slit {n : WithTop ℕ∞} {p : Plane}
    (hp : Complex.equivRealProd.symm p ∈ Complex.slitPlane) :
    ContDiffAt ℝ n angle p := by
  have h := (Complex.contDiffAt_log (n := n) hp).restrict_scalars ℝ
  have hc := h.comp p Complex.equivRealProdCLM.symm.contDiff.contDiffAt
  have h' := Complex.imCLM.contDiff.contDiffAt.comp p hc
  change ContDiffAt ℝ n (fun x : Plane => Complex.arg (Complex.equivRealProd.symm x)) p
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im] using h'

theorem radius_neg (p : Plane) : radius (-p) = radius p := by
  simp [radius, Polar.radius_eq]

theorem tau_neg (p : Plane) : tau (-p) = tau p := by
  simp only [tau, radius_neg]

private theorem angle_neg_cases {p : Plane} (hp : p ≠ 0) :
    angle (-p) = angle p + π ∨ angle (-p) = angle p - π := by
  let z := Complex.equivRealProd.symm p
  have hz : z ≠ 0 := by
    intro hz
    apply hp
    change p = (0,0)
    have e := congrArg Complex.equivRealProd hz
    simpa [z] using e
  change Complex.arg (Complex.equivRealProd.symm (-p)) = _ ∨
    Complex.arg (Complex.equivRealProd.symm (-p)) = _
  have he : Complex.equivRealProd.symm (-p) = -z := by
    change Complex.equivRealProdCLM.symm (-p) = -Complex.equivRealProdCLM.symm p
    rw [map_neg]
  rw [he]
  change Complex.arg (-z) = Complex.arg z + π ∨ Complex.arg (-z) = Complex.arg z - π
  rw [Complex.arg_neg_eq_arg_add_pi_iff, Complex.arg_neg_eq_arg_sub_pi_iff]
  rcases lt_trichotomy z.im 0 with him | him | him
  · exact Or.inl (Or.inl him)
  · rcases lt_trichotomy z.re 0 with hre | hre | hre
    · exact Or.inr (Or.inr ⟨him,hre⟩)
    · exact False.elim (hz (Complex.ext hre him))
    · exact Or.inl (Or.inr ⟨him,hre⟩)
  · exact Or.inr (Or.inl him)

theorem U_neg {P : Cylinder.LocalProfile} {p : Plane} (hp : p ∈ punctured P) :
    U P (-p) = - U P p := by
  have hp0 : p ≠ 0 := hp.2
  have ht := lt_tau_of_mem_disk hp0 hp.1
  unfold U Cylinder.physical
  rw [tau_neg]
  rcases angle_neg_cases hp0 with ha | ha
  · rw [ha, P.anti (tau p) ht (angle p), mul_neg]
  · have h := P.anti (tau p) ht (angle p - π)
    rw [sub_add_cancel] at h
    have h' : (P.jet (tau p) (angle p-π)).val = -(P.jet (tau p) (angle p)).val := by
      rw [h,neg_neg]
    rw [ha,h',mul_neg]

private theorem contDiffAt_u_slit (P : Cylinder.LocalProfile) {p : Plane}
    (hp : p ∈ punctured P) (hz : Complex.equivRealProd.symm p ∈ Complex.slitPlane) :
    ContDiffAt ℝ 2 (U P) p := by
  have hp0 : p ≠ 0 := hp.2
  have ht := lt_tau_of_mem_disk hp0 hp.1
  have hτ : ContDiffAt ℝ 2 tau p := contDiffAt_tau hp0
  have harg : ContDiffAt ℝ 2 angle p := angle_smooth_slit hz
  have hc : ContDiffAt ℝ 2 (fun q : Plane => (tau q, angle q)) p := hτ.prodMk harg
  have hh := (P.smooth _ (show (tau p, angle p) ∈ Ioi P.threshold ×ˢ univ from ⟨ht,trivial⟩)).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)
  have hn : tau p ≠ 0 := (lt_trans zero_lt_one (lt_trans P.one_lt ht)).ne'
  have hjet : ContDiffAt ℝ 2 (fun x : Plane => (P.jet (tau x) (angle x)).val) p :=
    ContDiffAt.comp (g := fun z : Plane => (P.jet z.1 z.2).val)
      (f := fun x : Plane => (tau x,angle x)) p hh hc
  exact ((Real.contDiff_exp.contDiffAt.comp p hτ).mul ((hτ.inv hn).pow 2)).mul hjet

theorem contDiffOn_u (P : Cylinder.LocalProfile) :
    ContDiffOn ℝ 2 (U P) (punctured P) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hp0 : p ≠ 0 := hp.2
  have hz : Complex.equivRealProd.symm p ≠ 0 := by
    rw [← norm_ne_zero_iff, ← radius_eq_norm_complex]; exact (radius_pos hp0).ne'
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with ha | ha
  · exact contDiffAt_u_slit P hp ha
  · have hm : -p ∈ punctured P := ⟨by change radius (-p) < exp (-P.threshold); rw [radius_neg]; exact hp.1,
          (neg_ne_zero.mpr hp0 : -p ≠ 0)⟩
    have ha' : Complex.equivRealProd.symm (-p) ∈ Complex.slitPlane := by
      change Complex.equivRealProdCLM.symm (-p) ∈ Complex.slitPlane
      rw [map_neg]; exact ha
    have h0 : ContDiffAt ℝ 2 (fun q : Plane => -(U P (-q))) p :=
      ((contDiffAt_u_slit P hm ha').comp p (contDiffAt_id.neg)).neg
    apply h0.congr_of_eventuallyEq
    filter_upwards [(isOpen_punctured P).mem_nhds hp] with q hq
    simp only [U_neg hq, neg_neg]

theorem contDiffOn_psi (P : Cylinder.LocalProfile) :
    ContDiffOn ℝ ∞ psi (punctured P) := by
  intro p hp
  have hp0 : p ≠ 0 := hp.2
  have ht := lt_tau_of_mem_disk hp0 hp.1
  have hn : tau p ≠ 0 := (lt_trans zero_lt_one (lt_trans P.one_lt ht)).ne'
  rw [show psi = fun x : Plane => (8*x.1*x.2) / (radius x^2 * tau x) by funext x; exact psi_cartesian x]
  exact ((show ContDiffAt ℝ ∞ (fun x : Plane => 8*x.1*x.2) p by fun_prop).div
    ((contDiffAt_radius hp0).pow 2 |>.mul (contDiffAt_tau hp0))
    (mul_ne_zero (pow_ne_zero 2 (radius_pos hp0).ne') hn)).contDiffWithinAt

private def cartB (p : Plane) : Plane :=
  let c := p.1 / radius p
  let s := p.2 / radius p
  let a := 8 * (2*c^2-1) / tau p
  let b := -4 * (2*s*c) / tau p^2
  ((a*c-b*s) / radius p,(a*s+b*c) / radius p)

theorem cos_angle {p : Plane} (hp : p ≠ 0) : cos (angle p) = p.1 / radius p := by
  apply (eq_div_iff (radius_pos hp).ne').2
  simpa only [mul_comm] using radius_cos p

theorem sin_angle {p : Plane} (hp : p ≠ 0) : sin (angle p) = p.2 / radius p := by
  apply (eq_div_iff (radius_pos hp).ne').2
  simpa only [mul_comm] using radius_sin p

private theorem B_eq_cartB {p : Plane} (hp : p ≠ 0) : B p = cartB p := by
  simp only [B, cartB, Cylinder.streamA, Cylinder.streamT, Real.cos_two_mul, Real.sin_two_mul,
    sin_angle hp, cos_angle hp]

theorem contDiffOn_b (P : Cylinder.LocalProfile) :
    ContDiffOn ℝ ∞ B (punctured P) := by
  intro p hp
  have hp0 : p ≠ 0 := hp.2
  have ht := lt_tau_of_mem_disk hp0 hp.1
  have hn : tau p ≠ 0 := (lt_trans zero_lt_one (lt_trans P.one_lt ht)).ne'
  have hr : radius p ≠ 0 := (radius_pos hp0).ne'
  have hrad : ContDiffAt ℝ ∞ radius p := contDiffAt_radius hp0
  have hτ : ContDiffAt ℝ ∞ tau p := contDiffAt_tau hp0
  have hcart : ContDiffAt ℝ ∞ cartB p := by
    unfold cartB; dsimp only
    fun_prop (disch := first | exact hr | exact hn | positivity)
  apply ContDiffAt.contDiffWithinAt
  apply hcart.congr_of_eventuallyEq
  filter_upwards [(isOpen_punctured P).mem_nhds hp] with q hq
  exact B_eq_cartB (show q ≠ 0 from hq.2)

end HYM092.Disc
