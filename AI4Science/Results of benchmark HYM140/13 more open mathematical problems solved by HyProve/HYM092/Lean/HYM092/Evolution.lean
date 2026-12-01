module

public import HYM092.Weak
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exponential evolution of a real eigenfunction in the maximal
distributional domain. The space-time identity is proved for arbitrary
smooth, time-compact tests on the cylinder. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal ContDiff
namespace HYM092

private def timeDirection {T : ℝ} (φ : TimeTest T) (z : ℝ × Plane) : ℝ :=
  fderiv ℝ φ.val z (1, 0)

private theorem continuous_timeDirection {T : ℝ} (φ : TimeTest T) :
    Continuous (timeDirection φ) :=
  ((contDiff_infty_iff_fderiv.mp φ.smooth).2.clm_apply contDiff_const).continuous

private theorem timeDirection_hasDerivAt {T : ℝ} (φ : TimeTest T) (t : ℝ) (x : Plane) :
    HasDerivAt (fun s => φ.val (s,x)) (timeDirection φ (t,x)) t := by
  have hf := (contDiff_infty_iff_fderiv.mp φ.smooth).1 (t,x)
  exact hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private def spatialSlice {T : ℝ} (φ : TimeTest T) (t : ℝ) : SpaceTest where
  val x := φ.val (t,x)
  smooth := φ.smooth.comp (contDiff_const.prodMk contDiff_id)
  periodic := φ.periodic t

private theorem bounded_cylinder {T : ℝ} {F : ℝ × Plane → ℝ} (hF : Continuous F) :
    MemLp F ∞ (cylinderVol T) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod compact_cell :
    IsCompact (Icc 0 T ×ˢ cell)).bddAbove_image hF.norm.continuousOn
  apply memLp_top_of_bound hF.aestronglyMeasurable C
  rw [cylinderVol, timeVol, cellVol, Measure.prod_restrict]
  apply ae_restrict_of_forall_mem (measurableSet_Ioo.prod compact_cell.measurableSet)
  intro z hz
  exact hC ⟨z, ⟨⟨hz.1.1.le,hz.1.2.le⟩,hz.2⟩, rfl⟩

/-- An exponential multiple of an L² spatial function has uniformly bounded
spatial L² norm on a finite forward time interval. -/
theorem exponential_linfty {v : Scalar} (hv : L2Scalar v) (T : ℝ) :
    LinftyTimeL2 T (fun t x => Real.exp t * v x) := by
  refine ⟨(Real.continuous_exp.comp continuous_fst).aestronglyMeasurable.mul
    (hv.comp_snd (timeVol T)).aestronglyMeasurable, ?_⟩
  refine ⟨‖Real.exp T‖₊ * (eLpNorm (lift v) 2 cellVol).toNNReal, ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo :
     MeasurableSet (Ioo 0 T))] with t ht
  refine ⟨hv.const_mul _, ?_⟩
  change eLpNorm ((Real.exp t) • lift v) 2 cellVol ≤ _
  rw [eLpNorm_const_smul, ENNReal.coe_mul, ENNReal.coe_toNNReal hv.eLpNorm_lt_top.ne]
  have hex : ‖Real.exp t‖ₑ ≤ (↑‖Real.exp T‖₊ : ℝ≥0∞) := by
    apply ENNReal.coe_le_coe.mpr
    change ‖Real.exp t‖ ≤ ‖Real.exp T‖
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact ht.2.le
  gcongr

/-- If a nonzero exponential multiple has an H¹ time slice, the original
spatial function belongs to H¹ as well. -/
theorem exponential_not_energy {v : Scalar} (hv : L2Scalar v) (hn : ¬ H1Scalar v)
    {T : ℝ} (hT : 0 < T) : ¬ L2TimeH1 T (fun t x => Real.exp t * v x) := by
  rintro ⟨_, g, _, hslice⟩
  have : (ae (timeVol T)).NeBot := ae_neBot.mpr (timeVol_ne_zero hT)
  obtain ⟨t,hg,hd⟩ := hslice.exists
  have he : H1Scalar (fun x => Real.exp t * v x) := ⟨hv.const_mul _,g t,hg,hd⟩
  have h := he.const_mul (Real.exp t)⁻¹
  apply hn
  simpa only [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero t), one_mul] using h

private def temporalIntegrand {T : ℝ} (φ : TimeTest T) (z : ℝ × Plane) : ℝ :=
  Real.exp z.1 * (timeDirection φ z + φ.val z)

private theorem continuous_temporalIntegrand {T : ℝ} (φ : TimeTest T) :
    Continuous (temporalIntegrand φ) :=
  (Real.continuous_exp.comp continuous_fst).mul ((continuous_timeDirection φ).add φ.smooth.continuous)

private theorem integral_time_zero {T : ℝ} (hT : 0 < T) (φ : TimeTest T) (x : Plane) :
    ∫ t, temporalIntegrand φ (t,x) ∂timeVol T = 0 := by
  have hd (s : ℝ) :
      HasDerivAt (fun t => Real.exp t * φ.val (t,x)) (temporalIntegrand φ (s,x)) s := by
    convert (Real.hasDerivAt_exp s).mul (timeDirection_hasDerivAt φ s x) using 1
    simp only [temporalIntegrand]
    ring
  have hc : Continuous (fun t => temporalIntegrand φ (t,x)) :=
    (continuous_temporalIntegrand φ).comp (continuous_id.prodMk continuous_const)
  obtain ⟨K,_,hK,hφ⟩ := φ.support_time
  have h0 : 0 ∉ K := fun h => (lt_irrefl 0) (hK h).1
  have htop : T ∉ K := fun h => (lt_irrefl T) (hK h).2
  rw [timeVol, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 T)]
  simp [hφ 0 h0 x, hφ T htop x]

theorem exponential_distribution {b : Velocity} {v : Scalar}
    (hgraph : OperatorGraph b v v) {T : ℝ} (hT : 0 < T) :
    DistributionalSolution T (fun _ => b) (fun t x => Real.exp t * v x) := by
  intro φ
  let F := temporalIntegrand φ
  have hF : Continuous F := continuous_temporalIntegrand φ
  have hv : L2Scalar v := hgraph.1
  have hi : Integrable (fun z : ℝ × Plane => lift v z.2 * F z) (cylinderVol T) :=
    ((hv.comp_snd (timeVol T)).integrable (by norm_num)).mul_of_top_left (bounded_cylinder hF)
  calc
    _ = ∫ t, ∫ x, lift v x * F (t,x) ∂cellVol ∂timeVol T := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      have hs := hgraph.2.2 (spatialSlice φ t)
      change weakOperator b v (fun x => φ.val (t,x)) = pairing v (fun x => φ.val (t,x)) at hs
      change pairing (fun x => Real.exp t * v x) (fun x => deriv (fun t' => φ.val (t',x)) t) +
        weakOperator b (fun x => Real.exp t * v x) (fun x => φ.val (t,x)) =
        ∫ x, lift v x * F (t,x) ∂cellVol
      rw [operator_const_mul b v _ (Real.exp t), hs, pairing_const_mul]
      have htime (x : Plane) := (timeDirection_hasDerivAt φ t x).deriv
      simp_rw [htime]
      have h1 := integrable_test (l2_integrable hv)
        ((continuous_timeDirection φ).comp (continuous_const.prodMk continuous_id) :
          Continuous (fun x => timeDirection φ (t,x)))
      have h2 := integrable_test (l2_integrable hv)
        (spatialSlice φ t).smooth.continuous
      change Integrable (fun x => lift v x * timeDirection φ (t,x)) cellVol at h1
      change Integrable (fun x => lift v x * φ.val (t,x)) cellVol at h2
      change Real.exp t * (∫ x, lift v x * timeDirection φ (t,x) ∂cellVol) +
        Real.exp t * (∫ x, lift v x * φ.val (t,x) ∂cellVol) =
        ∫ x, lift v x * (Real.exp t * (timeDirection φ (t,x) + φ.val (t,x))) ∂cellVol
      rw [← mul_add, ← integral_add h1 h2, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by dsimp; ring
    _ = ∫ x, ∫ t, lift v x * F (t,x) ∂timeVol T ∂cellVol := integral_integral_swap hi
    _ = 0 := by
      simp only [integral_const_mul, F, integral_time_zero hT φ, mul_zero, integral_zero]

/-- The eigenvalue-one orbit on every finite time interval. -/
theorem exponential_nonparabolic {b : Velocity} {v : Scalar} (hgraph : OperatorGraph b v v)
    (hn : ¬ H1Scalar v) {T : ℝ} (hT : 0 < T) :
    NonparabolicSolution T (fun _ => b) (fun t x => Real.exp t * v x) :=
  ⟨exponential_linfty hgraph.1 T, exponential_distribution hgraph hT,
    exponential_not_energy hgraph.1 hn hT⟩

theorem autonomous_of_eigenfunction {b : Velocity} {v : Scalar} (hb : L2Velocity b)
    (hdiv : DivergenceFree b) (hgraph : OperatorGraph b v v) (hn : ¬ H1Scalar v) :
    AutonomousStatement :=
  ⟨b, hb, hdiv, fun T hT => ⟨constant_drift_memLp hb T,
    fun t x => Real.exp t * v x, exponential_nonparabolic hgraph hn hT⟩⟩

end HYM092
