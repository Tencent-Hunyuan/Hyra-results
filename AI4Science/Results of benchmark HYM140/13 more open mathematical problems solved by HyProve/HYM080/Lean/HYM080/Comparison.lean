import HYM080.Heat
import HYM080.Duhamel
import HYM080.Uniqueness
import HYM080.WellPosed
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Translation covariance, order, and quantitative comparison for HYM080. -/

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal
namespace HYM080

/-- Adding the same horizontal and vertical displacement commutes with the heat operator. -/
theorem heat_translate {n : ℕ} (t : ℝ) (v : Transverse n → ℝ → ℝ)
    (a : Transverse n) (b : ℝ) (p : Transverse n) (z : ℝ) :
    heat t (fun q w => v (q + a) (w + b)) p z = heat t v (p + a) (z + b) := by
  unfold heat
  congr 1
  funext y
  dsimp only
  rw [add_right_comm p _ a, add_right_comm z _ b]

theorem subgraph_translate {n : ℕ} (γ : Transverse n → ℝ) (a : Transverse n) (b : ℝ) :
    subgraph (fun q => γ (q + a) - b) = fun q w => subgraph γ (q + a) (w + b) := by
  funext q w
  simp only [subgraph, le_sub_iff_add_le]

theorem IsMildSolution.translate {n : ℕ} {f : ℝ → ℝ} {γ : Transverse n → ℝ}
    {u : Field n} (hu : IsMildSolution f γ u) (a : Transverse n) (b : ℝ) :
    IsMildSolution f (fun q => γ (q + a) - b) (fun s q w => u s (q + a) (w + b)) := by
  constructor
  · exact hu.measurable.comp (show Measurable (fun v : ℝ × (Transverse n × ℝ) =>
      (v.1, v.2.1 + a, v.2.2 + b)) by fun_prop)
  · intro t ht p z
    exact hu.range t ht (p+a) (z+b)
  · intro t ht p z
    rw [hu.duhamel t ht (p+a) (z+b), subgraph_translate, heat_translate]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s _
    exact (heat_translate (t-s) (fun q w => f (u s q w)) a b p z).symm

theorem aemeasurable_graph_translate {n : ℕ} {γ : Transverse n → ℝ}
    (hg : AEMeasurable γ volume) (a : Transverse n) (b : ℝ) :
    AEMeasurable (fun q => γ (q + a) - b) volume := by
  exact (hg.comp_quasiMeasurePreserving (measurePreserving_add_right volume a).quasiMeasurePreserving).sub aemeasurable_const

/-- These are the two monotone reactions in the exponentially weighted equations. -/
theorem shifted_reaction_bounds {f : ℝ → ℝ} {K : ℝ≥0}
    (hK : LipschitzOnWith K f (Icc 0 1)) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    f x + K * x ≤ f y + K * y ∧ f y - K * y ≤ f x - K * x := by
  have h := hK.dist_le_mul y hy x hx
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  obtain ⟨hlo,hhi⟩ := abs_le.mp h
  constructor <;> linarith

/-- Transfer pointwise oscillation of a representative to each almost-everywhere
translated order relation needed by mild comparison. -/
theorem translated_graph_order {n : ℕ} {γ h : Transverse n → ℝ}
    (hγ : γ =ᵐ[volume] h) {L C : ℝ}
    (hc : ∀ p q, |h p - h q| ≤ L * ‖p-q‖ + C) (a : Transverse n) :
    (fun p => γ (p+a) - (L * ‖a‖ + C)) ≤ᵐ[volume] γ := by
  have htranslated : (fun p => γ (p+a)) =ᵐ[volume] (fun p => h (p+a)) :=
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp hγ
  filter_upwards [hγ, htranslated] with p hp hpa
  rw [hp,hpa,sub_le_iff_le_add']
  have hv := (abs_le.mp (hc (p+a) p)).2
  rw [add_sub_cancel_left] at hv
  linarith

/-- The adjusted reaction occurring after exponential weighting. -/
def adjustedSource {n : ℕ} (f : ℝ → ℝ) (κ : ℝ) (u : Field n) : Field n :=
  fun t p z => f (u t p z) + κ * u t p z

private theorem adjustedSource_measurable {n : ℕ} {u : Field n} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} (hf : Reaction f) (hu : IsMildSolution f γ u) (κ : ℝ) :
    Measurable (fun y : ℝ × (Transverse n × ℝ) =>
      if 0 < y.1 then adjustedSource f κ u y.1 y.2.1 y.2.2 else 0) := by
  classical
  let G := (Icc (0 : ℝ) 1).piecewise f (fun _ => (0:ℝ))
  have hG : Measurable G :=
    hf.regular.continuousOn.measurable_piecewise continuous_const.continuousOn measurableSet_Icc
  have h := (hG.comp hu.measurable).add
    ((measurable_const (a := κ)).mul hu.measurable)
  convert h using 1
  funext y
  by_cases ht : 0 < y.1
  · simp [adjustedSource, ht, G, hu.range y.1 ht y.2.1 y.2.2]
  · simp [ht, G, hf.at_zero]

private theorem adjustedSource_slice {n : ℕ} {u : Field n} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} (hf : Reaction f) (hu : IsMildSolution f γ u) (κ : ℝ) {s : ℝ} (hs : 0 < s) :
    Measurable (Function.uncurry (adjustedSource f κ u s)) := by
  have h := (adjustedSource_measurable hf hu κ).comp (by fun_prop :
    Measurable (fun y : (Transverse n × ℝ) => (s,y)))
  change Measurable (fun y : (Transverse n × ℝ) => adjustedSource f κ u s y.1 y.2)
  simpa [Function.comp_def, hs] using h

private theorem adjustedSource_bound {n : ℕ} {u : Field n} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} (hf : Reaction f) {K : ℝ≥0} (hK : LipschitzOnWith K f (Icc 0 1))
    (hu : IsMildSolution f γ u) (κ : ℝ) {s : ℝ} (hs : 0 < s) (p : Transverse n) (z : ℝ) :
    ‖adjustedSource f κ u s p z‖ ≤ K + |κ| := by
  let x := u s p z
  have hx : x ∈ Icc (0:ℝ) 1 := hu.range s hs p z
  have h := hK.dist_le_mul x hx 0 (by simp)
  rw [hf.at_zero, Real.dist_eq, Real.dist_eq, sub_zero,sub_zero,abs_of_nonneg hx.1] at h
  change ‖f x + κ * x‖ ≤ ↑K + |κ|
  calc
    ‖f x + κ * x‖ ≤ ‖f x‖ + ‖κ * x‖ := norm_add_le _ _
    _ = |f x| + |κ| * x := by simp [Real.norm_eq_abs,abs_of_nonneg hx.1]
    _ ≤ (K : ℝ) * x + |κ| * x := add_le_add h le_rfl
    _ ≤ (K : ℝ) * 1 + |κ| * 1 := add_le_add
        (mul_le_mul_of_nonneg_left hx.2 K.2) (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _))
    _ = ↑K + |κ| := by ring

private theorem shifted_heat_mono {n : ℕ} {u v : Field n} {γ δ : Transverse n → ℝ}
    {f : ℝ → ℝ} (hf : Reaction f) {K : ℝ≥0} (hK : LipschitzOnWith K f (Icc 0 1))
    (hu : IsMildSolution f γ u) (hv : IsMildSolution f δ v) {s : ℝ} (hs : 0 < s)
    (horder : ∀ (p : Transverse n) (z : ℝ), u s p z ≤ v s p z)
    (a : ℝ) (p : Transverse n) (z : ℝ) :
    heat a (adjustedSource f K u s) p z ≤ heat a (adjustedSource f K v s) p z ∧
    heat a (adjustedSource f (-K) v s) p z ≤ heat a (adjustedSource f (-K) u s) p z := by
  constructor
  · exact heat_mono (adjustedSource_slice hf hu K hs) (adjustedSource_bound hf hK hu K hs)
      (adjustedSource_slice hf hv K hs) (adjustedSource_bound hf hK hv K hs)
      (fun q w => (shifted_reaction_bounds hK (hu.range s hs q w) (hv.range s hs q w)
        (horder q w)).1) a p z
  · exact heat_mono (adjustedSource_slice hf hv (-K) hs) (adjustedSource_bound hf hK hv (-K) hs)
      (adjustedSource_slice hf hu (-K) hs) (adjustedSource_bound hf hK hu (-K) hs)
      (fun q w => by
        simpa [adjustedSource,neg_mul,sub_eq_add_neg] using
          (shifted_reaction_bounds hK (hu.range s hs q w) (hv.range s hs q w) (horder q w)).2)
      a p z

private theorem bounded_source_data {n : ℕ} {u : Field n} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} (hf : Reaction f) (hu : IsMildSolution f γ u) :
    PositiveFieldMeasurable (fun s q w => f (u s q w)) ∧
      PositiveFieldBounded (fun s q w => f (u s q w)) := by
  obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith
  constructor
  · simpa only [adjustedSource,zero_mul,add_zero] using adjustedSource_measurable hf hu 0
  · refine ⟨(K : ℝ),fun s hs p z => ?_⟩
    simpa only [adjustedSource,zero_mul,add_zero,abs_zero] using
      adjustedSource_bound hf hK hu 0 hs p z

private theorem bounded_subgraph {n : ℕ} (γ : Transverse n → ℝ) :
    ∃ C : ℝ, ∀ p z, ‖subgraph γ p z‖ ≤ C := by
  exact ⟨1, norm_subgraph_le γ⟩

private theorem positiveFieldBounded_of_mild {n : ℕ} {u : Field n} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} (hu : IsMildSolution f γ u) : PositiveFieldBounded u :=
  ⟨1,fun s hs q z => by rw [Real.norm_eq_abs,abs_of_nonneg (hu.range s hs q z).1]; exact (hu.range s hs q z).2⟩

/-- Restart at any strictly positive time. Only almost-everywhere
measurability of the original graph is required. -/
theorem IsMildSolution.restart {n : ℕ} {u : Field n} {γ : Transverse n → ℝ} {f : ℝ → ℝ}
    (hu : IsMildSolution f γ u) (hf : Reaction f) (hg : AEMeasurable γ volume)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (p : Transverse n) (z : ℝ) :
    u t p z = heat (t-s) (u s) p z + ∫ r in Ioo s t, heat (t-r) (fun q w => f (u r q w)) p z := by
  let g := hg.mk γ
  have hm : Measurable g := hg.measurable_mk
  have he : γ =ᵐ[volume] g := hg.ae_eq_mk
  have hug : IsMildSolution f g u := (mildSolution_congr_graph he).mp hu
  obtain ⟨hmF,hbF⟩ := bounded_source_data hf hu
  exact duhamel_restart (measurable_subgraph hm) (bounded_subgraph g)
    hmF hbF hug.duhamel hs hst p z

/-- The exponentially weighted mild formula for the original a.e. graph. -/
theorem IsMildSolution.killed {n : ℕ} {u : Field n} {γ : Transverse n → ℝ} {f : ℝ → ℝ}
    (hu : IsMildSolution f γ u) (hf : Reaction f) (hg : AEMeasurable γ volume)
    (κ : ℝ) {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    u t p z = Real.exp (-κ*t) * heat t (subgraph γ) p z +
      ∫ s in Ioo 0 t, Real.exp (-κ*(t-s)) * heat (t-s) (adjustedSource f κ u s) p z := by
  let g := hg.mk γ
  have hm : Measurable g := hg.measurable_mk
  have he : γ =ᵐ[volume] g := hg.ae_eq_mk
  have hug : IsMildSolution f g u := (mildSolution_congr_graph he).mp hu
  obtain ⟨hmF,hbF⟩ := bounded_source_data hf hu
  rw [heat_subgraph_congr_of_ae he ht p z]
  exact killed_of_duhamel κ (measurable_subgraph hm) (bounded_subgraph g)
    hmF hbF hu.measurable (positiveFieldBounded_of_mild hu) hug.duhamel t ht p z

/-- A.e. ordered initial graphs produce pointwise ordered positive-time solutions. -/
theorem mild_compare {n : ℕ} {u v : Field n} {γ δ : Transverse n → ℝ} {f : ℝ → ℝ}
    (hf : Reaction f) (hg : AEMeasurable γ volume) (hd : AEMeasurable δ volume)
    (hgd : γ ≤ᵐ[volume] δ) (hu : IsMildSolution f γ u) (hv : IsMildSolution f δ v)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) : u t p z ≤ v t p z := by
  obtain ⟨K,H,hH,hmatch⟩ := hf.exists_damping
  have hGG : ∀ s q w, initialHeat γ s q w ≤ initialHeat δ s q w := by
    intro s q w
    by_cases hs : 0 < s
    · simpa [initialHeat,hs] using heat_subgraph_mono_ae hg hd hgd hs q w
    · simp [initialHeat,hs]
  have huu := mild_unique hf hu (dampedLimit_isMild_ae hg hf hH hmatch) ht p z
  have hvv := mild_unique hf hv (dampedLimit_isMild_ae hd hf hH hmatch) ht p z
  rw [huu,hvv]
  exact dampedLimit_mono hH (initialHeat_borel hg) (initialHeat_borel hd)
    (initialHeat_unit γ) (initialHeat_unit δ) hGG t p z

theorem IsMildSolution.antitone_vertical {n : ℕ} {u : Field n} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} (hu : IsMildSolution f γ u) (hf : Reaction f) (hg : AEMeasurable γ volume)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) : Antitone (u t p) := by
  intro z w hzw
  have hmass : (fun q : Transverse n => γ (q+0) - (w-z)) ≤ᵐ[volume] γ :=
    ae_of_all _ fun q => by simp only [add_zero]; linarith
  have h := mild_compare hf (aemeasurable_graph_translate hg 0 (w-z)) hg hmass
    (hu.translate 0 (w-z)) hu ht p z
  simpa only [add_zero,add_sub_cancel] using h

/-- Coarse initial horizontal increments propagate to a height-shifted order
on the solution for every positive time. -/
theorem IsMildSolution.coarse_translate {n : ℕ} {u : Field n} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} (hu : IsMildSolution f γ u) (hf : Reaction f) (hg : AEMeasurable γ volume)
    (L C : ℝ) (hshift : ∀ a : Transverse n,
      (fun q => γ (q+a) - (L * ‖a‖ + C)) ≤ᵐ[volume] γ)
    {t : ℝ} (ht : 0 < t) (p q : Transverse n) (z : ℝ) :
    u t q (z + (L * ‖q-p‖ + C)) ≤ u t p z := by
  have h := mild_compare hf (aemeasurable_graph_translate hg (q-p) (L * ‖q-p‖ + C))
    hg (hshift (q-p)) (hu.translate (q-p) (L * ‖q-p‖ + C)) hu ht p z
  simpa only [add_sub_cancel] using h

private theorem weighted_adjusted_integrable {n : ℕ} {u : Field n} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} (hf : Reaction f) {K : ℝ≥0} (hK : LipschitzOnWith K f (Icc 0 1))
    (hu : IsMildSolution f γ u) (κ t : ℝ) (p : Transverse n) (z : ℝ) :
    IntegrableOn (fun s => Real.exp (-κ*(t-s))*heat (t-s) (adjustedSource f κ u s) p z)
      (Ioo 0 t) :=
  integrableOn_weighted_heat_time κ t (adjustedSource_measurable hf hu κ)
    ⟨(K : ℝ)+|κ|,fun _ hs => adjustedSource_bound hf hK hu κ hs⟩ p z

/-- Quantitative two-sided Gaussian comparison for an ordered pair of subgraph solutions. -/
theorem mild_heat_gap_bounds {n : ℕ} {u v : Field n} {γ δ : Transverse n → ℝ} {f : ℝ → ℝ}
    (hf : Reaction f) {K : ℝ≥0} (hK : LipschitzOnWith K f (Icc 0 1))
    (hg : AEMeasurable γ volume) (hd : AEMeasurable δ volume) (hgd : γ ≤ᵐ[volume] δ)
    (hu : IsMildSolution f γ u) (hv : IsMildSolution f δ v)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    Real.exp (-(K:ℝ)*t) * (heat t (subgraph δ) p z - heat t (subgraph γ) p z) ≤
      v t p z - u t p z ∧
    v t p z - u t p z ≤ Real.exp ((K:ℝ)*t) * (heat t (subgraph δ) p z - heat t (subgraph γ) p z) := by
  have horder (s : ℝ) (hs : 0 < s) (q : Transverse n) (w : ℝ) :=
    mild_compare hf hg hd hgd hu hv hs q w
  have hlow := setIntegral_mono_on (weighted_adjusted_integrable hf hK hu K t p z)
    (weighted_adjusted_integrable hf hK hv K t p z) measurableSet_Ioo
    (fun s hs => mul_le_mul_of_nonneg_left
      (shifted_heat_mono hf hK hu hv hs.1 (horder s hs.1) (t-s) p z).1 (Real.exp_pos _).le)
  have hhigh := setIntegral_mono_on (weighted_adjusted_integrable hf hK hv (-(K:ℝ)) t p z)
    (weighted_adjusted_integrable hf hK hu (-(K:ℝ)) t p z) measurableSet_Ioo
    (fun s hs => mul_le_mul_of_nonneg_left
      (shifted_heat_mono hf hK hu hv hs.1 (horder s hs.1) (t-s) p z).2 (Real.exp_pos _).le)
  constructor
  · rw [hu.killed hf hg K ht, hv.killed hf hd K ht]
    linarith only [hlow]
  · rw [hu.killed hf hg (-(K:ℝ)) ht, hv.killed hf hd (-(K:ℝ)) ht]
    simp only [neg_neg] at *
    linarith only [hhigh]

/-- Upper Gaussian control at both vertical ends. Both estimates have the
same Lipschitz constant K for the reaction on the unit interval. -/
theorem IsMildSolution.endpoint_heat_bounds {n : ℕ} {u : Field n} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} (hu : IsMildSolution f γ u) (hf : Reaction f) {K : ℝ≥0}
    (hK : LipschitzOnWith K f (Icc 0 1)) (hg : AEMeasurable γ volume)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    u t p z ≤ Real.exp ((K:ℝ)*t) * heat t (subgraph γ) p z ∧
    1 - u t p z ≤ Real.exp ((K:ℝ)*t) * (1 - heat t (subgraph γ) p z) := by
  let κ : ℝ := -(K:ℝ)
  have hh (s : ℝ) (hs : 0 < s) :
      κ ≤ heat (t-s) (adjustedSource f κ u s) p z ∧
      heat (t-s) (adjustedSource f κ u s) p z ≤ 0 := by
    have hx (q : Transverse n) (w : ℝ) :
        κ ≤ adjustedSource f κ u s q w ∧ adjustedSource f κ u s q w ≤ 0 := by
      obtain ⟨h0,h1⟩ := hu.range s hs q w
      have hlow := (shifted_reaction_bounds hK (hu.range s hs q w)
        (show (1:ℝ) ∈ Icc 0 1 by simp) h1).2
      have hhi := (shifted_reaction_bounds hK (show (0:ℝ) ∈ Icc 0 1 by simp)
        (hu.range s hs q w) h0).2
      change -(K:ℝ) ≤ f (u s q w) + (-(K:ℝ)) * u s q w ∧ _
      simp only [hf.at_zero,hf.at_one,mul_zero,mul_one,zero_sub,sub_zero] at hlow hhi
      constructor
      · linarith only [hlow]
      · change f (u s q w) + (-(K:ℝ)) * u s q w ≤ 0
        linarith only [hhi]
    have h0 := heat_mono (v := fun _ _ => κ) measurable_const
      (fun _ _ => le_refl ‖κ‖) (adjustedSource_slice hf hu κ hs)
      (adjustedSource_bound hf hK hu κ hs) (fun q w => (hx q w).1) (t-s) p z
    have h1 := heat_mono (adjustedSource_slice hf hu κ hs) (adjustedSource_bound hf hK hu κ hs)
      (w := fun _ _ => (0:ℝ)) measurable_const (fun _ _ => le_refl ‖(0:ℝ)‖)
      (fun q w => (hx q w).2) (t-s) p z
    simpa only [heat_const] using And.intro h0 h1
  have hlow := setIntegral_mono_on
    ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-κ*(t-s))*κ)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)
    (weighted_adjusted_integrable hf hK hu κ t p z) measurableSet_Ioo
    (fun s hs => mul_le_mul_of_nonneg_left (hh s hs.1).1 (Real.exp_pos _).le)
  have hhi : (∫ s in Ioo 0 t, Real.exp (-κ*(t-s))*heat (t-s) (adjustedSource f κ u s) p z) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hh s hs.1).2
  rw [damped_weight_mass κ t ht.le] at hlow
  have heq := hu.killed hf hg κ ht p z
  have hsign : -κ = (K:ℝ) := neg_neg _
  rw [hsign] at heq hlow hhi
  constructor <;> linarith only [heq,hlow,hhi]

end HYM080
