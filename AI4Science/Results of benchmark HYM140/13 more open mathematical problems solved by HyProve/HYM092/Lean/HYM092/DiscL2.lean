module

public import HYM092.DiscSmooth
public import HYM092.PolarMeasure
public import HYM092.ProfileRegularity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space

/-! The change of variables r=exp(-τ) cancels the exp(τ) factor in the
squared scalar and drift norms. The remaining tails are integrable powers. -/

public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace HYM092.Disc

private theorem invPowStrip {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 < k) :
    IntegrableOn (fun z : Plane => z.1⁻¹ ^ k) (Polar.strip T) := by
  have hk' : -(k : ℝ) < -1 := neg_lt_neg (by exact_mod_cast hk : (1:ℝ) < k)
  have hr : IntegrableOn (fun x : ℝ => x⁻¹ ^ k) (Ioi T) := by
    refine (integrableOn_Ioi_rpow_of_lt hk' hT).congr_fun (fun x hx => ?_) measurableSet_Ioi
    change x ^ (-(k:ℝ)) = x⁻¹ ^ k
    rw [Real.rpow_neg (lt_trans hT hx).le, Real.rpow_natCast, inv_pow]
  have hθ : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (-π) π) := integrableOn_const (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  change Integrable _ ((volume.prod volume).restrict (Ioi T ×ˢ Ioo (-π) π))
  rw [← Measure.prod_restrict]
  simpa only [mul_one] using hr.mul_prod hθ

private theorem measurable_punctured {P : Cylinder.LocalProfile} {f : Plane → ℝ}
    (hf : ContinuousOn f (punctured P)) :
    AEStronglyMeasurable f (volume.restrict (disk (exp (-P.threshold)))) := by
  have he : punctured P =ᵐ[(volume : Measure Plane)] disk (exp (-P.threshold)) := by
    filter_upwards [(volume : Measure Plane).ae_ne (0 : Plane)] with p hp
    simp [punctured, hp]
  rw [← Measure.restrict_congr_set he]
  exact hf.aestronglyMeasurable (isOpen_punctured P).measurableSet

theorem disk_finite (R : ℝ) : (volume : Measure Plane) (disk R) < ⊤ := by
  have hs : disk R ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    intro p hp
    change radius p < R at hp
    have hx := abs_le_of_sq_le_sq (show p.1^2 ≤ radius p^2 by
      change p.1^2 ≤ Polar.radius p^2
      rw [Polar.radius_sq]; linarith [sq_nonneg p.2]) (Polar.radius_nonneg p)
    have hy := abs_le_of_sq_le_sq (show p.2^2 ≤ radius p^2 by
      change p.2^2 ≤ Polar.radius p^2
      rw [Polar.radius_sq]; linarith [sq_nonneg p.1]) (Polar.radius_nonneg p)
    exact ⟨abs_le.mp (hx.trans hp.le), abs_le.mp (hy.trans hp.le)⟩
  exact (measure_mono hs).trans_lt ((isCompact_Icc.prod isCompact_Icc).measure_lt_top (μ := volume))

theorem umemLp (P : Cylinder.LocalProfile) :
    MemLp (U P) 2 (volume.restrict (disk (exp (-P.threshold)))) := by
  obtain ⟨C,hC,hr⟩ := P.asymptotic
  apply (memLp_two_iff_integrable_sq (measurable_punctured (contDiffOn_u P).continuousOn)).2
  apply (Polar.integrableOn_disk_iff P.threshold _).2
  have hp : ContinuousOn (fun z : Plane => Cylinder.physical P z.1 z.2) (Polar.strip P.threshold) := by
    exact P.contDiffOn_physical.continuousOn.mono (prod_mono_right (subset_univ _))
  have hc_exp : Continuous (fun z : Plane => exp (-z.1)^2) := by fun_prop
  have hmeas := (hc_exp.continuousOn.mul (hp.pow 2)).aestronglyMeasurable (μ := (volume : Measure Plane))
    (Polar.measurableSet_strip P.threshold)
  have hbound := (invPowStrip (lt_trans zero_lt_one P.one_lt) (k := 4) (by norm_num)).const_mul ((C+1)^2)
  have hi : IntegrableOn (fun z : Plane => exp (-z.1)^2 * (Cylinder.physical P z.1 z.2)^2)
      (Polar.strip P.threshold) := by
    refine hbound.mono' hmeas (ae_restrict_of_forall_mem (Polar.measurableSet_strip _) fun z hz => ?_)
    have ht := lt_trans P.one_lt hz.1
    have htz : 0 < z.1 := by linarith
    have hh := hr z.1 hz.1 z.2
    have hc : C / z.1 ≤ C := (div_le_iff₀ htz).2 (by nlinarith)
    have hz1 : |(P.jet z.1 z.2).val| ≤ C+1 := by
      calc
        _ = |((P.jet z.1 z.2).val - cos z.2) + cos z.2| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
        _ ≤ C+1 := by
          linarith [abs_nonneg ((P.jet z.1 z.2).da + sin z.2),
            abs_nonneg ((P.jet z.1 z.2).dt), abs_cos_le_one z.2]
    have hz2 : (P.jet z.1 z.2).val^2 ≤ (C+1)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ = (exp (-z.1) * Cylinder.physical P z.1 z.2)^2 := (mul_pow _ _ 2).symm
      _ = (z.1⁻¹^2 * (P.jet z.1 z.2).val)^2 := by
        congr 1
        unfold Cylinder.physical Cylinder.factor
        rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = z.1⁻¹^4 * (P.jet z.1 z.2).val^2 := by ring
      _ ≤ z.1⁻¹^4 * (C+1)^2 := mul_le_mul_of_nonneg_left hz2 (by positivity)
      _ = _ := mul_comm _ _
  exact hi.congr_fun (fun z hz => by rw [U_cylPoint P _ _ hz.2]) (Polar.measurableSet_strip _)

private theorem drift_sq_weight_bound {t θ : ℝ} (ht : 1 ≤ t) :
    exp (-t)^2 * ((driftOnCylinder t θ).1^2 + (driftOnCylinder t θ).2^2) ≤ 80*t⁻¹^2 := by
  rw [drift_sq, mul_div_cancel₀ _ (by positivity : exp (-t)^2 ≠ 0)]
  have h0 : 0 ≤ t⁻¹ := by positivity
  have h1 : t⁻¹ ≤ 1 := by exact inv_le_one_of_one_le₀ ht
  have hc := abs_cos_le_one (2*θ)
  have hs := abs_sin_le_one (2*θ)
  have hcos : cos (2*θ)^2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [mul_nonneg (sub_nonneg.mpr hc) (by positivity : 0 ≤ |cos (2*θ)|+1)]
  have hsin : sin (2*θ)^2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by positivity : 0 ≤ |sin (2*θ)|+1)]
  have hpow : t⁻¹^4 ≤ t⁻¹^2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
  simp only [Cylinder.streamA, Cylinder.streamT, div_eq_mul_inv, ← inv_pow, mul_pow]
  nlinarith [mul_nonneg (sq_nonneg t⁻¹) (sub_nonneg.mpr hcos),
    mul_nonneg (by positivity : 0 ≤ t⁻¹^4) (sub_nonneg.mpr hsin)]

private theorem component_memLp (P : Cylinder.LocalProfile) (c : Plane → ℝ)
    (hc : Continuous c) (hb : ∀ z : Plane, (c z)^2 ≤ z.1^2+z.2^2)
    (hsm : ContinuousOn (fun p => c (B p)) (punctured P)) :
    MemLp (fun p => c (B p)) 2 (volume.restrict (disk (exp (-P.threshold)))) := by
  apply (memLp_two_iff_integrable_sq (measurable_punctured hsm)).2
  apply (Polar.integrableOn_disk_iff P.threshold _).2
  let g := fun z : Plane => exp (-z.1)^2 * c (driftOnCylinder z.1 z.2)^2
  have hg : ContinuousOn g (Polar.strip P.threshold) := by
    intro z hz
    have h0 : z.1 ≠ 0 := (lt_trans zero_lt_one (lt_trans P.one_lt hz.1)).ne'
    apply ContinuousAt.continuousWithinAt
    dsimp [g,driftOnCylinder,Cylinder.streamT,Cylinder.streamA]
    fun_prop (disch := first | exact h0 | positivity)
  have hbound := (invPowStrip (lt_trans zero_lt_one P.one_lt) (k := 2) (by norm_num)).const_mul 80
  have hi : IntegrableOn g (Polar.strip P.threshold) := by
    refine hbound.mono' (hg.aestronglyMeasurable (Polar.measurableSet_strip _))
      (ae_restrict_of_forall_mem (Polar.measurableSet_strip _) fun z hz => ?_)
    change ‖exp (-z.1)^2 * c (driftOnCylinder z.1 z.2)^2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _)).trans
      (drift_sq_weight_bound (lt_trans P.one_lt hz.1).le)
  exact hi.congr_fun (fun z hz => by dsimp [g]; rw [B_cylPoint _ _ hz.2]) (Polar.measurableSet_strip _)

theorem bmemLp (P : Cylinder.LocalProfile) :
    MemLp (fun p => (B p).1) 2 (volume.restrict (disk (exp (-P.threshold)))) ∧
    MemLp (fun p => (B p).2) 2 (volume.restrict (disk (exp (-P.threshold)))) := by
  exact ⟨component_memLp P Prod.fst continuous_fst (fun z => by nlinarith [sq_nonneg z.2])
      (continuous_fst.comp_continuousOn (contDiffOn_b P).continuousOn),
    component_memLp P Prod.snd continuous_snd (fun z => by nlinarith [sq_nonneg z.1])
      (continuous_snd.comp_continuousOn (contDiffOn_b P).continuousOn)⟩

theorem psimemLp (P : Cylinder.LocalProfile) :
    MemLp psi 2 (volume.restrict (disk (exp (-P.threshold)))) := by
  let _ : IsFiniteMeasure (volume.restrict (disk (exp (-P.threshold)))) :=
    ⟨by simpa using disk_finite (exp (-P.threshold))⟩
  refine (memLp_top_of_bound (measurable_punctured (contDiffOn_psi P).continuousOn) 4 ?_).mono_exponent le_top
  exact ae_restrict_of_forall_mem (Polar.measurableSet_disk _) fun p hp => psi_bound hp

end HYM092.Disc
