import HYM080.Duhamel
import HYM080.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! The monotone, damped Picard construction for HYM080. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology
namespace HYM080

/-- The added linear reaction makes the Picard operator order preserving. -/
structure DampedReaction (K : ℝ) (H : ℝ → ℝ) : Prop where
  positive : 0 < K
  continuous : Continuous H
  monotone : Monotone H
  zero : H 0 = 0
  one : H 1 = K

theorem DampedReaction.maps {K : ℝ} {H : ℝ → ℝ} (h : DampedReaction K H)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : H a ∈ Icc (0 : ℝ) K :=
  ⟨h.zero ▸ h.monotone ha.1, h.one ▸ h.monotone ha.2⟩

theorem Reaction.exists_damping {f : ℝ → ℝ} (hf : Reaction f) :
    ∃ (K : ℝ) (H : ℝ → ℝ), DampedReaction K H ∧
      ∀ x ∈ Icc (0 : ℝ) 1, H x = f x + K * x := by
  obtain ⟨L, hL⟩ := hf.regular.exists_lipschitzOnWith (by norm_num) (convex_Icc 0 1) isCompact_Icc
  let c : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcr : ∀ x, c x ∈ Icc 0 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcm : Monotone c := fun _ _ h => max_le_max_left _ (min_le_min_left _ h)
  have hid {x : ℝ} (hx : x ∈ Icc 0 1) : c x = x := by
    simp [c, min_eq_right hx.2, max_eq_right hx.1]
  let K : ℝ := L + 1
  let H : ℝ → ℝ := fun x => f (c x) + K * c x
  have hcont : Continuous (fun x => f (c x)) := hf.regular.continuousOn.comp_continuous hc hcr
  refine ⟨K, H, ⟨by dsimp [K]; positivity, hcont.add (hc.const_mul K), ?_, ?_, ?_⟩, ?_⟩
  · intro x y hxy
    have h := hL.dist_le_mul (c x) (hcr x) (c y) (hcr y)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hcm hxy))] at h
    have h' := (le_abs_self (f (c x) - f (c y))).trans h
    dsimp [H, K]
    nlinarith [hcm hxy]
  · simp [H, c, hf.at_zero]
  · simp [H, c, hf.at_one]
  · intro x hx
    simp [H, hid hx]

/-- Joint Borel measurability, including the value chosen at nonpositive times. -/
def FieldBorel {n : ℕ} (u : Field n) : Prop :=
  Measurable (fun y : ℝ × (Transverse n × ℝ) => u y.1 y.2.1 y.2.2)

def UnitField {n : ℕ} (u : Field n) : Prop :=
  ∀ (t : ℝ) (p : Transverse n) (z : ℝ), u t p z ∈ Icc (0 : ℝ) 1

/-- The reaction convolution in the iteration. -/
def dampedIntegrand {n : ℕ} (K : ℝ) (H : ℝ → ℝ) (u : Field n)
    (t : ℝ) (p : Transverse n) (z s : ℝ) : ℝ :=
  Real.exp (-K * (t - s)) * heat (t - s) (fun q w => H (u s q w)) p z

def dampedStep {n : ℕ} (K : ℝ) (H : ℝ → ℝ) (G u : Field n) : Field n :=
  fun t p z => if 0 < t then Real.exp (-K * t) * G t p z +
      ∫ s in Ioo 0 t, dampedIntegrand K H u t p z s
    else 0

def dampedApprox {n : ℕ} (K : ℝ) (H : ℝ → ℝ) (G : Field n) : ℕ → Field n
  | 0 => fun _ _ _ => 0
  | m + 1 => dampedStep K H G (dampedApprox K H G m)

def dampedLimit {n : ℕ} (K : ℝ) (H : ℝ → ℝ) (G : Field n) : Field n :=
  fun t p z => ⨆ m : ℕ, dampedApprox K H G m t p z

theorem damped_weight_mass (K t : ℝ) (ht : 0 ≤ t) :
    ∫ s in Ioo 0 t, Real.exp (-K * (t - s)) * K = 1 - Real.exp (-K * t) := by
  have hd (s : ℝ) : HasDerivAt (fun r => Real.exp (-K * (t-r))) (Real.exp (-K*(t-s))*K) s := by
    simpa [Pi.sub_apply, id_def] using
      (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-K)).exp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun s _ => hd s) (by apply Continuous.intervalIntegrable; fun_prop)

private abbrev Spacetime (n : ℕ) := ℝ × (Transverse n × ℝ)

/-- Measurability before time integration; the Gaussian probability is fixed. -/
theorem dampedIntegrand_measurable {n : ℕ} {K : ℝ} {H : ℝ → ℝ} {u : Field n}
    (hH : Continuous H) (hu : FieldBorel u) :
    Measurable (fun a : Spacetime n × ℝ =>
      dampedIntegrand K H u a.1.1 a.1.2.1 a.1.2.2 a.2) := by
  let shifted (a : (Spacetime n × ℝ) × (Transverse n × ℝ)) : Spacetime n :=
    (a.1.2, a.1.1.2.1 + Real.sqrt (2 * (a.1.1.1 - a.1.2)) • a.2.1,
     a.1.1.2.2 + Real.sqrt (2 * (a.1.1.1 - a.1.2)) * a.2.2)
  have hm : Measurable shifted := by unfold shifted; fun_prop
  have hint := (hH.measurable.comp (hu.comp hm)).stronglyMeasurable.integral_prod_right'
    (ν := standardNoise n)
  apply Measurable.mul _ hint.measurable
  fun_prop

theorem dampedStep_borel {n : ℕ} {K : ℝ} {H : ℝ → ℝ} {G u : Field n}
    (hH : Continuous H) (hG : FieldBorel G) (hu : FieldBorel u) :
    FieldBorel (dampedStep K H G u) := by
  have hm := dampedIntegrand_measurable (K := K) hH hu
  let S : Set (Spacetime n × ℝ) := {a | 0 < a.2 ∧ a.2 < a.1.1}
  have hS : MeasurableSet S := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
  have hh := (hm.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
  have heq (a : Spacetime n) :
      (∫ s, S.indicator (fun v : Spacetime n × ℝ =>
          dampedIntegrand K H u v.1.1 v.1.2.1 v.1.2.2 v.2) (a,s)) =
      ∫ s in Ioo 0 a.1, dampedIntegrand K H u a.1 a.2.1 a.2.2 s := by
    rw [← integral_indicator measurableSet_Ioo]
    rfl
  have hi : Measurable (fun a : Spacetime n =>
      ∫ s in Ioo 0 a.1, dampedIntegrand K H u a.1 a.2.1 a.2.2 s) := by
    simp_rw [← heq]
    exact hh.measurable
  unfold FieldBorel dampedStep
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (((by fun_prop : Measurable (fun a : Spacetime n => Real.exp (-K * a.1))).mul hG).add hi)
    measurable_const

private def noiseReaction {n : ℕ} (H : ℝ → ℝ) (u : Field n) (t : ℝ)
    (p : Transverse n) (z s : ℝ) (y : Transverse n × ℝ) : ℝ :=
  H (u s (p + Real.sqrt (2 * (t-s)) • y.1) (z + Real.sqrt (2 * (t-s)) * y.2))

private theorem noiseReaction_measurable {n : ℕ} {H : ℝ → ℝ} {u : Field n}
    (hH : Continuous H) (hu : FieldBorel u) (t : ℝ) (p : Transverse n) (z s : ℝ) :
    Measurable (noiseReaction H u t p z s) := by
  unfold noiseReaction
  exact hH.measurable.comp (hu.comp (by fun_prop : Measurable (fun y : Transverse n × ℝ =>
    (s, p + Real.sqrt (2 * (t-s)) • y.1, z + Real.sqrt (2 * (t-s)) * y.2))))

private theorem noiseReaction_unit {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {u : Field n}
    (hH : DampedReaction K H) (hu : UnitField u)
    (t : ℝ) (p : Transverse n) (z s : ℝ) (y : Transverse n × ℝ) :
    noiseReaction H u t p z s y ∈ Icc 0 K :=
  hH.maps (hu _ _ _)

private theorem noiseReaction_integrable {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {u : Field n}
    (hH : DampedReaction K H) (hu : UnitField u) (hm : FieldBorel u)
    (t : ℝ) (p : Transverse n) (z s : ℝ) :
    Integrable (noiseReaction H u t p z s) (standardNoise n) := by
  apply Integrable.of_bound (noiseReaction_measurable hH.continuous hm _ _ _ _).aestronglyMeasurable K
  apply ae_of_all
  intro y
  obtain ⟨h0,hk⟩ := noiseReaction_unit hH hu t p z s y
  rwa [Real.norm_eq_abs,abs_of_nonneg h0]

private theorem heat_reaction_bounds {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {u : Field n}
    (hH : DampedReaction K H) (hu : UnitField u)
    (t : ℝ) (p : Transverse n) (z s : ℝ) :
    heat (t-s) (fun q w => H (u s q w)) p z ∈ Icc 0 K := by
  change (∫ y, noiseReaction H u t p z s y ∂standardNoise n) ∈ Icc 0 K
  constructor
  · exact integral_nonneg (fun y => (noiseReaction_unit hH hu t p z s y).1)
  · apply (le_abs_self _).trans
    have h := norm_integral_le_of_norm_le_const (μ := standardNoise n)
      (f := noiseReaction H u t p z s) (C := K) (ae_of_all _ fun y => by
        obtain ⟨h0,hk⟩ := noiseReaction_unit hH hu t p z s y
        rwa [Real.norm_eq_abs,abs_of_nonneg h0])
    simpa using h

private theorem dampedIntegrand_bounds {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {u : Field n}
    (hH : DampedReaction K H) (hu : UnitField u)
    (t : ℝ) (p : Transverse n) (z s : ℝ) :
    dampedIntegrand K H u t p z s ∈ Icc 0 (Real.exp (-K * (t-s)) * K) := by
  obtain ⟨hl,hr⟩ := heat_reaction_bounds hH hu t p z s
  exact ⟨mul_nonneg (Real.exp_pos _).le hl, mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le⟩

private theorem integrand_bound {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {u : Field n}
    (hH : DampedReaction K H) (hu : UnitField u)
    (t : ℝ) (p : Transverse n) (z : ℝ) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    ‖dampedIntegrand K H u t p z s‖ ≤ K := by
  obtain ⟨hl,hr⟩ := dampedIntegrand_bounds hH hu t p z s
  rw [Real.norm_eq_abs,abs_of_nonneg hl]
  apply hr.trans
  exact mul_le_of_le_one_left hH.positive.le <| Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH.positive.le) (sub_nonneg.mpr hs.2.le))

private theorem dampedIntegrand_integrableOn {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {u : Field n}
    (hH : DampedReaction K H) (hu : UnitField u) (hm : FieldBorel u)
    (t : ℝ) (p : Transverse n) (z : ℝ) :
    IntegrableOn (dampedIntegrand K H u t p z) (Ioo 0 t) := by
  have hs := (dampedIntegrand_measurable (K := K) hH.continuous hm).comp
    (measurable_prodMk_left (x := ((t,p,z) : Spacetime n)))
  apply Integrable.of_bound hs.aestronglyMeasurable K
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  exact integrand_bound hH hu t p z hs

theorem dampedStep_unit {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G u : Field n}
    (hH : DampedReaction K H) (hG : UnitField G) (hu : UnitField u) (hm : FieldBorel u) :
    UnitField (dampedStep K H G u) := by
  intro t p z
  by_cases ht : 0 < t
  · simp only [dampedStep, ht, ↓reduceIte]
    constructor
    · exact add_nonneg (mul_nonneg (Real.exp_pos _).le (hG _ _ _).1)
        (integral_nonneg (fun s => (dampedIntegrand_bounds hH hu t p z s).1))
    · have hbound := setIntegral_mono_on (dampedIntegrand_integrableOn hH hu hm t p z)
          (s := Ioo 0 t) (g := fun s => Real.exp (-K*(t-s))*K)
          ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-K*(t-s))*K)).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self) measurableSet_Ioo
          (fun s _ => (dampedIntegrand_bounds hH hu t p z s).2)
      rw [damped_weight_mass K t ht.le] at hbound
      have hfirst := mul_le_mul_of_nonneg_left (hG t p z).2 (Real.exp_pos (-K*t)).le
      linarith
  · simp [dampedStep, ht]

private theorem dampedConvolution_mono {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {u v : Field n}
    (hH : DampedReaction K H) (hu : UnitField u) (hv : UnitField v)
    (hmu : FieldBorel u) (hmv : FieldBorel v) (huv : ∀ t p z, u t p z ≤ v t p z)
    (t : ℝ) (p : Transverse n) (z : ℝ) :
    (∫ s in Ioo 0 t, dampedIntegrand K H u t p z s) ≤
      ∫ s in Ioo 0 t, dampedIntegrand K H v t p z s := by
  apply setIntegral_mono_on (dampedIntegrand_integrableOn hH hu hmu t p z)
    (dampedIntegrand_integrableOn hH hv hmv t p z) measurableSet_Ioo
  intro s _
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact integral_mono (noiseReaction_integrable hH hu hmu t p z s)
    (noiseReaction_integrable hH hv hmv t p z s) (fun _ => hH.monotone (huv _ _ _))


theorem dampedStep_mono {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G G' u v : Field n}
    (hH : DampedReaction K H) (hu : UnitField u) (hv : UnitField v)
    (hmu : FieldBorel u) (hmv : FieldBorel v)
    (huv : ∀ t p z, u t p z ≤ v t p z) (hGG : ∀ t p z, G t p z ≤ G' t p z) :
    ∀ t p z, dampedStep K H G u t p z ≤ dampedStep K H G' v t p z := by
  intro t p z
  by_cases ht : 0 < t
  · simp only [dampedStep, ht, ↓reduceIte]
    apply add_le_add (mul_le_mul_of_nonneg_left (hGG _ _ _) (Real.exp_pos _).le)
    exact dampedConvolution_mono hH hu hv hmu hmv huv t p z
  · simp [dampedStep,ht]

theorem dampedApprox_borel {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G : Field n}
    (hH : DampedReaction K H) (hm : FieldBorel G) (m : ℕ) :
    FieldBorel (dampedApprox K H G m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih => exact dampedStep_borel hH.continuous hm ih

theorem dampedApprox_unit {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G : Field n}
    (hH : DampedReaction K H) (hm : FieldBorel G) (hG : UnitField G) (m : ℕ) :
    UnitField (dampedApprox K H G m) := by
  induction m with
  | zero => exact fun _ _ _ => ⟨le_rfl, zero_le_one⟩
  | succ m ih => exact dampedStep_unit hH hG ih (dampedApprox_borel hH hm m)

theorem dampedApprox_succ_le {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G : Field n}
    (hH : DampedReaction K H) (hm : FieldBorel G) (hG : UnitField G) (m : ℕ) :
    ∀ t p z, dampedApprox K H G m t p z ≤ dampedApprox K H G (m+1) t p z := by
  induction m with
  | zero => exact fun t p z => (dampedApprox_unit hH hm hG 1 t p z).1
  | succ m ih =>
    exact dampedStep_mono hH (dampedApprox_unit hH hm hG m) (dampedApprox_unit hH hm hG _)
      (dampedApprox_borel hH hm _) (dampedApprox_borel hH hm _) ih (fun _ _ _ => le_rfl)

theorem dampedApprox_tendsto {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G : Field n}
    (hH : DampedReaction K H) (hm : FieldBorel G) (hG : UnitField G)
    (t : ℝ) (p : Transverse n) (z : ℝ) :
    Tendsto (fun m => dampedApprox K H G m t p z) atTop (𝓝 (dampedLimit K H G t p z)) := by
  apply tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun m => dampedApprox_succ_le hH hm hG m t p z))
  exact ⟨1, forall_mem_range.mpr (fun m => (dampedApprox_unit hH hm hG m t p z).2)⟩

theorem dampedLimit_borel {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G : Field n}
    (hH : DampedReaction K H) (hm : FieldBorel G) :
    FieldBorel (dampedLimit K H G) :=
  Measurable.iSup (fun m => dampedApprox_borel hH hm m)

theorem dampedLimit_unit {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G : Field n}
    (hH : DampedReaction K H) (hm : FieldBorel G) (hG : UnitField G) :
    UnitField (dampedLimit K H G) := by
  intro t p z
  exact isClosed_Icc.mem_of_tendsto (dampedApprox_tendsto hH hm hG t p z)
    (.of_forall fun m => dampedApprox_unit hH hm hG m t p z)

theorem dampedLimit_mono {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G G' : Field n}
    (hH : DampedReaction K H) (hm : FieldBorel G) (hm' : FieldBorel G')
    (hG : UnitField G) (hG' : UnitField G') (hGG : ∀ t p z, G t p z ≤ G' t p z)
    (t : ℝ) (p : Transverse n) (z : ℝ) :
    dampedLimit K H G t p z ≤ dampedLimit K H G' t p z := by
  have h (m : ℕ) : ∀ a b c, dampedApprox K H G m a b c ≤ dampedApprox K H G' m a b c := by
    induction m with
    | zero => exact fun _ _ _ => le_rfl
    | succ m ih =>
      exact dampedStep_mono hH (dampedApprox_unit hH hm hG m) (dampedApprox_unit hH hm' hG' m)
        (dampedApprox_borel hH hm m) (dampedApprox_borel hH hm' m) ih hGG
  exact le_of_tendsto_of_tendsto (dampedApprox_tendsto hH hm hG _ _ _)
    (dampedApprox_tendsto hH hm' hG' _ _ _) (.of_forall fun m => h m _ _ _)

private theorem heat_limit_of_picard {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G : Field n}
    (hH : DampedReaction K H) (hm : FieldBorel G) (hG : UnitField G)
    (t : ℝ) (p : Transverse n) (z s : ℝ) :
    Tendsto (fun m => heat (t-s) (fun q w => H (dampedApprox K H G m s q w)) p z)
      atTop (𝓝 (heat (t-s) (fun q w => H (dampedLimit K H G s q w)) p z)) := by
  apply tendsto_integral_of_dominated_convergence (μ := standardNoise n)
    (F := fun m => noiseReaction H (dampedApprox K H G m) t p z s)
    (f := noiseReaction H (dampedLimit K H G) t p z s) (fun _ => K)
  · exact fun m => (noiseReaction_measurable hH.continuous (dampedApprox_borel hH hm m)
      t p z s).aestronglyMeasurable
  · exact integrable_const K
  · intro m
    apply ae_of_all
    intro y
    obtain ⟨hl,hr⟩ := noiseReaction_unit hH (dampedApprox_unit hH hm hG m) t p z s y
    rwa [Real.norm_eq_abs, abs_of_nonneg hl]
  · exact ae_of_all _ fun y => hH.continuous.continuousAt.tendsto.comp
      (dampedApprox_tendsto hH hm hG s _ _)

/-- The actual pointwise fixed point on the whole positive time axis. -/
theorem dampedLimit_fixed {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G : Field n}
    (hH : DampedReaction K H) (hm : FieldBorel G) (hG : UnitField G)
    (t : ℝ) (p : Transverse n) (z : ℝ) :
    dampedLimit K H G t p z = dampedStep K H G (dampedLimit K H G) t p z := by
  have h₁ := (dampedApprox_tendsto hH hm hG t p z).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique (f := fun m => dampedApprox K H G (m+1) t p z)
    h₁ ?_
  change Tendsto (fun m => dampedStep K H G (dampedApprox K H G m) t p z) atTop _
  by_cases ht : 0 < t
  · simp only [dampedStep, ht, ↓reduceIte]
    apply tendsto_const_nhds.add
    apply tendsto_integral_of_dominated_convergence (bound := fun _ => K)
    · exact fun m => (dampedIntegrand_integrableOn hH (dampedApprox_unit hH hm hG m)
        (dampedApprox_borel hH hm m) t p z).aestronglyMeasurable
    · exact integrable_const K
    · intro m
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      exact integrand_bound hH (dampedApprox_unit hH hm hG m) t p z hs
    · exact ae_of_all _ fun s => tendsto_const_nhds.mul (heat_limit_of_picard hH hm hG t p z s)
  · simp [dampedStep, ht]

/-- Range, regularity in the measurable sense and the damped reaction equation. -/
theorem exists_damped_solution {n : ℕ} {f : ℝ → ℝ} (hf : Reaction f)
    {G : Field n} (hm : FieldBorel G) (hG : UnitField G) :
    ∃ (K : ℝ) (u : Field n), 0 < K ∧ FieldBorel u ∧ UnitField u ∧
      ∀ t : ℝ, 0 < t → ∀ (p : Transverse n) (z : ℝ),
        u t p z = Real.exp (-K*t) * G t p z +
          ∫ s in Ioo 0 t, Real.exp (-K*(t-s)) *
            heat (t-s) (fun q w => f (u s q w) + K * u s q w) p z := by
  obtain ⟨K,H,hH,hagrees⟩ := hf.exists_damping
  let u := dampedLimit K H G
  have hr : UnitField u := dampedLimit_unit hH hm hG
  refine ⟨K,u,hH.positive,dampedLimit_borel hH hm,hr,?_⟩
  intro t ht p z
  have h := dampedLimit_fixed hH hm hG t p z
  simp only [dampedStep, ht, ↓reduceIte] at h
  apply h.trans
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  change Real.exp (-K*(t-s)) * heat (t-s) (fun q w => H (u s q w)) p z = _
  have he : (fun q w => H (u s q w)) = (fun q w => f (u s q w) + K * u s q w) :=
    funext fun q => funext fun w => hagrees _ (hr _ _ _)
  rw [he]

/-- The truncated-at-zero initial heat field. Positive time uses exactly the
Gaussian evolution of the original subgraph; nonpositive time is outside
the problem and set to zero. -/
def initialHeat {n : ℕ} (γ : Transverse n → ℝ) : Field n :=
  fun t p z => if 0 < t then heat t (subgraph γ) p z else 0

theorem initialHeat_unit {n : ℕ} (γ : Transverse n → ℝ) : UnitField (initialHeat γ) := by
  intro t p z
  by_cases h : 0 < t
  · simp only [initialHeat, h, ↓reduceIte]
    constructor
    · apply heat_nonneg
      intro q w
      unfold subgraph
      split <;> positivity
    · apply (le_abs_self _).trans
      apply heat_norm_le
      intro q w
      unfold subgraph
      split <;> simp
  · simp [initialHeat,h]

theorem initialHeat_borel_of_measurable {n : ℕ} {γ : Transverse n → ℝ}
    (hγ : Measurable γ) : FieldBorel (initialHeat γ) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (measurable_heat (measurable_subgraph hγ)) measurable_const

theorem dampedLimit_positive_eq {n : ℕ} {γ : Transverse n → ℝ} {K : ℝ} {f H : ℝ → ℝ}
    (hm : FieldBorel (initialHeat γ)) (hH : DampedReaction K H)
    (hmatch : ∀ x ∈ Icc (0 : ℝ) 1, H x = f x + K * x)
    (t : ℝ) (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    let u := dampedLimit K H (initialHeat γ)
    u t p z = Real.exp (-K*t) * heat t (subgraph γ) p z +
      ∫ s in Ioo 0 t, Real.exp (-K*(t-s)) *
        heat (t-s) (fun q w => f (u s q w) + K*u s q w) p z := by
  intro u
  have hr : UnitField u := dampedLimit_unit hH hm (initialHeat_unit γ)
  have h := dampedLimit_fixed hH hm (initialHeat_unit γ) t p z
  simp only [dampedStep, ht, ↓reduceIte] at h
  refine h.trans ?_
  change Real.exp (-K*t) * (if 0<t then heat t (subgraph γ) p z else 0) + _ = _
  simp only [ht, ↓reduceIte]
  apply congrArg (fun v : ℝ => Real.exp (-K*t) * heat t (subgraph γ) p z + v)
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  change Real.exp (-K*(t-s)) * heat (t-s) (fun q w => H (u s q w)) p z = _
  have he : (fun q w => H (u s q w)) = (fun q w => f (u s q w) + K * u s q w) :=
    funext fun q => funext fun w => hmatch _ (hr _ _ _)
  rw [he]

/-- Quantitative comparison: the damped difference of the initial heat fields
is a pointwise lower bound for the difference of the constructed solutions. -/
theorem dampedLimit_gap {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G G' : Field n}
    (hH : DampedReaction K H) (hm : FieldBorel G) (hm' : FieldBorel G')
    (hG : UnitField G) (hG' : UnitField G') (hGG : ∀ t p z, G t p z ≤ G' t p z)
    (t : ℝ) (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    Real.exp (-K*t) * (G' t p z - G t p z) ≤ dampedLimit K H G' t p z - dampedLimit K H G t p z := by
  have h := dampedConvolution_mono hH (dampedLimit_unit hH hm hG) (dampedLimit_unit hH hm' hG')
    (dampedLimit_borel hH hm) (dampedLimit_borel hH hm') (dampedLimit_mono hH hm hm' hG hG' hGG) t p z
  rw [dampedLimit_fixed hH hm' hG' t p z, dampedLimit_fixed hH hm hG t p z]
  simp only [dampedStep, ht, ↓reduceIte]
  linarith

/-- The reaction preserves quantitative separation from both endpoints. -/
theorem dampedLimit_heat_bounds {n : ℕ} {H : ℝ → ℝ} {K : ℝ} {G : Field n}
    (hH : DampedReaction K H) (hm : FieldBorel G) (hG : UnitField G)
    (t : ℝ) (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    Real.exp (-K*t) * G t p z ≤ dampedLimit K H G t p z ∧
    dampedLimit K H G t p z ≤ 1 - Real.exp (-K*t)*(1-G t p z) := by
  let u := dampedLimit K H G
  have hu : UnitField u := dampedLimit_unit hH hm hG
  have hmu : FieldBorel u := dampedLimit_borel hH hm
  have hlow : 0 ≤ ∫ s in Ioo 0 t, dampedIntegrand K H u t p z s :=
    integral_nonneg (fun s => (dampedIntegrand_bounds hH hu t p z s).1)
  have hhigh := setIntegral_mono_on (dampedIntegrand_integrableOn hH hu hmu t p z)
    (s := Ioo 0 t) (g := fun s => Real.exp (-K*(t-s))*K)
    ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-K*(t-s))*K)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) measurableSet_Ioo
    (fun s _ => (dampedIntegrand_bounds hH hu t p z s).2)
  rw [damped_weight_mass K t ht.le] at hhigh
  have hfixed := dampedLimit_fixed hH hm hG t p z
  change u t p z = dampedStep K H G u t p z at hfixed
  simp only [dampedStep, ht, ↓reduceIte] at hfixed
  change _ ≤ u t p z ∧ u t p z ≤ _
  constructor <;> linarith

theorem dampedLimit_isMild {n : ℕ} {γ : Transverse n → ℝ} (hγ : Measurable γ)
    {K : ℝ} {f H : ℝ → ℝ} (_hf : Reaction f) (hH : DampedReaction K H)
    (hmatch : ∀ x ∈ Icc (0 : ℝ) 1, H x = f x + K * x) :
    IsMildSolution f γ (dampedLimit K H (initialHeat γ)) := by
  let u := dampedLimit K H (initialHeat γ)
  have hG := initialHeat_borel_of_measurable hγ
  have hu : FieldBorel u := dampedLimit_borel hH hG
  have hr : UnitField u := dampedLimit_unit hH hG (initialHeat_unit γ)
  have hup : PositiveFieldMeasurable u := Measurable.ite
    (measurableSet_lt measurable_const measurable_fst) hu measurable_const
  have hbu : PositiveFieldBounded u := ⟨1, fun s _ p z => by
    obtain ⟨a,b⟩ := hr s p z
    rwa [Real.norm_eq_abs, abs_of_nonneg a]⟩
  let F : Field n := fun s p z => f (u s p z)
  have hF : FieldBorel F := by
    unfold FieldBorel
    have he (a : Spacetime n) : F a.1 a.2.1 a.2.2 =
        H (u a.1 a.2.1 a.2.2) - K * u a.1 a.2.1 a.2.2 := by
      dsimp [F]
      rw [hmatch _ (hr _ _ _)]
      ring
    simp_rw [he]
    exact (hH.continuous.measurable.comp hu).sub ((measurable_const (a := K)).mul hu)
  have hFp : PositiveFieldMeasurable F := Measurable.ite
    (measurableSet_lt measurable_const measurable_fst) hF measurable_const
  have hbF : PositiveFieldBounded F := by
    refine ⟨K, fun s _ p z => ?_⟩
    have hv := hr s p z
    have hsrc := hH.maps hv
    have h := hmatch _ hv
    change ‖f (u s p z)‖ ≤ K
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hv.2 hH.positive.le, hsrc.1]
    · nlinarith [mul_nonneg hH.positive.le hv.1, hsrc.2]
  have hb0 : ∃ C : ℝ, ∀ (q : Transverse n) (w : ℝ), ‖subgraph γ q w‖ ≤ C := by
    exact ⟨1, norm_subgraph_le γ⟩
  exact ⟨hup, fun s _ p z => hr s p z, duhamel_of_killed K (measurable_subgraph hγ)
    hb0 hFp hbF hup hbu (dampedLimit_positive_eq hG hH hmatch)⟩

/-- Null-set changes of a graph leave every initial heat field at a positive time unchanged. -/
theorem initialHeat_congr_ae {n : ℕ} {γ η : Transverse n → ℝ}
    (hγη : γ =ᵐ[volume] η) : initialHeat γ = initialHeat η := by
  funext t p z
  by_cases ht : 0 < t
  · simpa only [initialHeat, ht, ↓reduceIte] using heat_subgraph_congr_of_ae hγη ht p z
  · simp [initialHeat, ht]

theorem initialHeat_borel {n : ℕ} {γ : Transverse n → ℝ}
    (hγ : AEMeasurable γ volume) : FieldBorel (initialHeat γ) := by
  exact measurable_positive_heat_subgraph hγ

theorem dampedLimit_isMild_ae {n : ℕ} {γ : Transverse n → ℝ} (hγ : AEMeasurable γ volume)
    {K : ℝ} {f H : ℝ → ℝ} (hf : Reaction f) (hH : DampedReaction K H)
    (hmatch : ∀ x ∈ Icc (0 : ℝ) 1, H x = f x + K * x) :
    IsMildSolution f γ (dampedLimit K H (initialHeat γ)) := by
  rw [initialHeat_congr_ae hγ.ae_eq_mk]
  exact (mildSolution_congr_graph hγ.ae_eq_mk).mpr
    (dampedLimit_isMild hγ.measurable_mk hf hH hmatch)

/-- Existence for every measurable subgraph, in every transverse dimension. -/
theorem mild_exists {n : ℕ} {γ : Transverse n → ℝ} (hγ : AEMeasurable γ volume)
    {f : ℝ → ℝ} (hf : Reaction f) : ∃ u : Field n, IsMildSolution f γ u := by
  obtain ⟨K,H,hH,hmatch⟩ := hf.exists_damping
  exact ⟨_,dampedLimit_isMild_ae hγ hf hH hmatch⟩

/-- Positive-time existence and uniqueness for arbitrary Lebesgue-measurable
subgraph heights, with no geometric or front assumptions. -/
theorem wellPosed_of_reaction {n : ℕ} {γ : Transverse n → ℝ} {f : ℝ → ℝ}
    (hf : Reaction f) (hγ : AEMeasurable γ volume) : WellPosed f γ :=
  ⟨mild_exists hγ hf, fun _ _ hu hv _ ht p z => mild_unique hf hu hv ht p z⟩

end HYM080
