module

public import HYM092.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-! Integrability of weak pairings, linearity of the maximal graph and
stability of the weak Sobolev space under real linear operations. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff
namespace HYM092

theorem compact_cell : IsCompact cell := isCompact_Icc.prod isCompact_Icc

instance finite_cellVol : IsFiniteMeasure cellVol := by
  constructor
  simpa [cellVol] using compact_cell.measure_lt_top (μ := (volume : Measure Plane))

instance finite_timeVol (T : ℝ) : IsFiniteMeasure (timeVol T) := by
  constructor
  simp [timeVol, Real.volume_Ioo]

theorem timeVol_ne_zero {T : ℝ} (hT : 0 < T) : timeVol T ≠ 0 := by
  intro h
  have hz := congrArg (fun μ : Measure ℝ => μ univ) h
  simp [timeVol, Real.volume_Ioo, hT.not_ge] at hz

theorem smooth_dx {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dx f) := by
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem smooth_dy {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dy f) := by
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem smooth_lap {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) :=
  (smooth_dx (smooth_dx hf)).add (smooth_dy (smooth_dy hf))

theorem test_memLp_top {φ : Plane → ℝ} (hf : Continuous φ) : MemLp φ ∞ cellVol := by
  obtain ⟨C,hC⟩ := compact_cell.bddAbove_image hf.norm.continuousOn
  apply memLp_top_of_bound hf.aestronglyMeasurable C
  exact ae_restrict_of_forall_mem compact_cell.measurableSet fun x hx => hC ⟨x,hx,rfl⟩

theorem integrable_test {a : Plane → ℝ} (ha : Integrable a cellVol)
    {φ : Plane → ℝ} (hf : Continuous φ) :
    Integrable (fun x => a x * φ x) cellVol :=
  ha.mul_of_top_left (test_memLp_top hf)

theorem l2_integrable {a : Scalar} (ha : L2Scalar a) : Integrable (lift a) cellVol :=
  MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) ha

theorem l2_mul_integrable {a b : Scalar} (ha : L2Scalar a) (hb : L2Scalar b) :
    Integrable (lift (fun x => a x * b x)) cellVol :=
  MemLp.integrable_mul ha hb

theorem pairing_const_mul (c : ℝ) (a : Scalar) (φ : Plane → ℝ) :
    pairing (fun x => c*a x) φ = c*pairing a φ := by
  simp only [pairing, mul_assoc, integral_const_mul]

theorem pairing_sub {a b : Scalar} {φ : Plane → ℝ} (ha : Integrable (lift a) cellVol)
    (hb : Integrable (lift b) cellVol) (hφ : Continuous φ) :
    pairing (fun x => a x - b x) φ = pairing a φ - pairing b φ := by
  simp only [pairing, sub_mul]
  exact integral_sub (integrable_test ha hφ) (integrable_test hb hφ)

theorem operator_const_mul (b : Velocity) (a : Scalar) (φ : Plane → ℝ) (c : ℝ) :
    weakOperator b (fun x => c * a x) φ = c * weakOperator b a φ := by
  simp only [weakOperator, mul_assoc, pairing_const_mul, mul_add]

theorem operator_sub {b : Velocity} {u v : Scalar} (hb : L2Velocity b)
    (hu : L2Scalar u) (hv : L2Scalar v) (φ : SpaceTest) :
    weakOperator b (fun x => u x - v x) φ.val =
    weakOperator b u φ.val - weakOperator b v φ.val := by
  simp only [weakOperator, sub_mul]
  rw [pairing_sub (l2_integrable hu) (l2_integrable hv) (smooth_lap φ.smooth).continuous,
    pairing_sub (l2_mul_integrable (b := fun x => (b x).1) hu hb.1) (l2_mul_integrable (b := fun x => (b x).1) hv hb.1)
      (smooth_dx φ.smooth).continuous,
    pairing_sub (l2_mul_integrable (b := fun x => (b x).2) hu hb.2) (l2_mul_integrable (b := fun x => (b x).2) hv hb.2)
      (smooth_dy φ.smooth).continuous]
  ring

theorem H1Scalar.const_mul {u : Scalar} (hu : H1Scalar u) (c : ℝ) :
    H1Scalar (fun x => c * u x) := by
  obtain ⟨hu,g,hg,hd⟩ := hu
  refine ⟨hu.const_mul c, fun x => (c * (g x).1, c * (g x).2),
    ⟨hg.1.const_mul c, hg.2.const_mul c⟩, ?_⟩
  intro φ
  obtain ⟨hx,hy⟩ := hd φ
  dsimp only [Prod.fst, Prod.snd]
  simp only [pairing_const_mul, hx, hy, mul_neg, and_self]

theorem H1Scalar.sub {u v : Scalar} (hu : H1Scalar u) (hv : H1Scalar v) :
    H1Scalar (fun x => u x - v x) := by
  obtain ⟨hu,g,hg,hdg⟩ := hu
  obtain ⟨hv,k,hk,hdk⟩ := hv
  refine ⟨hu.sub hv, fun x => ((g x).1 - (k x).1, (g x).2 - (k x).2),
    ⟨hg.1.sub hk.1, hg.2.sub hk.2⟩, ?_⟩
  intro φ
  obtain ⟨gx,gy⟩ := hdg φ
  obtain ⟨kx,ky⟩ := hdk φ
  dsimp only [Prod.fst, Prod.snd]
  constructor
  · rw [pairing_sub (l2_integrable hu) (l2_integrable hv) (smooth_dx φ.smooth).continuous,
      pairing_sub (l2_integrable (a := fun x => (g x).1) hg.1) (l2_integrable (a := fun x => (k x).1) hk.1) φ.smooth.continuous, gx, kx]
    ring
  · rw [pairing_sub (l2_integrable hu) (l2_integrable hv) (smooth_dy φ.smooth).continuous,
      pairing_sub (l2_integrable (a := fun x => (g x).2) hg.2) (l2_integrable (a := fun x => (k x).2) hk.2) φ.smooth.continuous, gy, ky]
    ring

theorem constant_drift_memLp {b : Velocity} (hb : L2Velocity b) (T : ℝ) :
    L2TimeVelocity T (fun _ => b) :=
  ⟨hb.1.comp_snd (timeVol T), hb.2.comp_snd (timeVol T)⟩

end HYM092
