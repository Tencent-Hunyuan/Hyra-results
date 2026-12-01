import HYM080.Heat
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-! Uniqueness of bounded mild solutions using only the pointwise Duhamel
equation and the probability-kernel contraction estimate. No restart identity
or differentiability of the solutions is needed. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal
namespace HYM080

variable {n : ℕ} {f : ℝ → ℝ} {γ : Transverse n → ℝ}

theorem Reaction.exists_lipschitzOnWith (hf : Reaction f) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc 0 1) :=
  hf.regular.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc

/-- Use zero at nonpositive times to obtain a jointly measurable source on the entire space. -/
private def source (f : ℝ → ℝ) (u : Field n) : Field n :=
  fun t p z => f (if 0 < t then u t p z else 0)

private theorem value_mem {u : Field n} (hu : IsMildSolution f γ u) (t : ℝ)
    (p : Transverse n) (z : ℝ) : (if 0 < t then u t p z else 0) ∈ Icc 0 1 := by
  split_ifs with ht
  · exact hu.range t ht p z
  · exact ⟨le_rfl, zero_le_one⟩

private theorem source_measurable {u : Field n} (hf : Reaction f) (hu : IsMildSolution f γ u) :
    Measurable (fun y : ℝ × (Transverse n × ℝ) => source f u y.1 y.2.1 y.2.2) := by
  let val (y : ℝ × (Transverse n × ℝ)) : Icc (0 : ℝ) 1 :=
    ⟨if 0 < y.1 then u y.1 y.2.1 y.2.2 else 0, value_mem hu _ _ _⟩
  have hval : Measurable val := hu.measurable.subtype_mk
  exact hf.regular.continuousOn.domRestrict.measurable.comp hval

theorem IsMildSolution.measurable_reaction {u : Field n} (hu : IsMildSolution f γ u)
    (hf : Reaction f) :
    Measurable (fun y : ℝ × (Transverse n × ℝ) =>
      f (if 0 < y.1 then u y.1 y.2.1 y.2.2 else 0)) :=
  source_measurable hf hu

private theorem source_bound {u : Field n} (hf : Reaction f) (hu : IsMildSolution f γ u)
    {K : ℝ≥0} (hK : LipschitzOnWith K f (Icc 0 1)) (t : ℝ) (p : Transverse n) (z : ℝ) :
    ‖source f u t p z‖ ≤ (K : ℝ) := by
  let a := if 0 < t then u t p z else 0
  have ha : a ∈ Icc 0 1 := value_mem hu t p z
  have h := hK.dist_le_mul a ha 0 ⟨le_rfl, zero_le_one⟩
  rw [hf.at_zero, dist_zero_right, Real.dist_eq, sub_zero, abs_of_nonneg ha.1] at h
  exact h.trans (mul_le_of_le_one_right K.2 ha.2)

private theorem duhamel_with_source {u : Field n} (hu : IsMildSolution f γ u)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    u t p z = heat t (subgraph γ) p z + ∫ s in Ioo 0 t, heat (t-s) (source f u s) p z := by
  rw [hu.duhamel t ht p z]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have heq : (fun q w => f (u s q w)) = source f u s := by
    funext q w
    simp only [source, ite_eq_left hs.1]
  exact congrArg (fun v => heat (t-s) v p z) heq

private theorem integrated_factorial_bound (K : ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioo 0 t, K * ((K * s) ^ k / k.factorial)) =
      (K * t) ^ (k + 1) / (k + 1).factorial := by
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) t =ᵐ[volume] Ioc 0 t),
    ← intervalIntegral.integral_of_le ht]
  have heq (s : ℝ) : K * ((K * s) ^ k / k.factorial) =
      (K ^ (k + 1) / k.factorial) * s ^ k := by
    rw [mul_pow, pow_succ]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ, mul_pow]
  simp only [zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Each Duhamel substitution contributes one time simplex, giving the factorial. -/
theorem mild_difference_le {u v : Field n} (hf : Reaction f)
    (hu : IsMildSolution f γ u) (hv : IsMildSolution f γ v)
    {K : ℝ≥0} (hK : LipschitzOnWith K f (Icc 0 1)) (k : ℕ) :
    ∀ t : ℝ, 0 < t → ∀ p z, ‖u t p z - v t p z‖ ≤ ((K : ℝ) * t) ^ k / k.factorial := by
  induction k with
  | zero =>
    intro t ht p z
    obtain ⟨hu0, hu1⟩ := hu.range t ht p z
    obtain ⟨hv0, hv1⟩ := hv.range t ht p z
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  | succ k ih =>
    intro t ht p z
    have huS := source_measurable hf hu
    have hvS := source_measurable hf hv
    have hUS := source_bound hf hu hK
    have hVS := source_bound hf hv hK
    have hsum (s : ℝ) (hs : s ∈ Ioo 0 t) :
        ‖heat (t-s) (source f u s) p z - heat (t-s) (source f v s) p z‖ ≤
          (K : ℝ) * (((K : ℝ) * s)^k / k.factorial) := by
      apply heat_norm_sub_le (v := source f u s) (w := source f v s)
        (huS.comp (measurable_const.prodMk measurable_id)) (hUS s)
        (hvS.comp (measurable_const.prodMk measurable_id)) (hVS s) _ (t-s) p z
      intro q w
      have h := hK.dist_le_mul _ (hu.range s hs.1 q w) _ (hv.range s hs.1 q w)
      simpa only [source, ite_eq_left hs.1, dist_eq_norm] using
        h.trans (mul_le_mul_of_nonneg_left (ih s hs.1 q w) K.2)
    rw [duhamel_with_source hu ht p z, duhamel_with_source hv ht p z,
      add_sub_add_left_eq_sub,
      ← integral_sub (integrableOn_heat_time huS (fun s _ => hUS s) p z)
        (integrableOn_heat_time hvS (fun s _ => hVS s) p z)]
    calc
      _ ≤ ∫ s in Ioo 0 t, (K : ℝ) * (((K : ℝ) * s)^k / k.factorial) := by
        apply norm_integral_le_of_norm_le
        · exact (show Continuous (fun s : ℝ => (K : ℝ) * (((K : ℝ) * s)^k / k.factorial))
              by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 t) measurableSet_Ioo] with s hs
          exact hsum s hs
      _ = _ := integrated_factorial_bound K k ht.le

theorem mild_unique {u v : Field n} (hf : Reaction f) (hu : IsMildSolution f γ u)
    (hv : IsMildSolution f γ v) {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    u t p z = v t p z := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith
  have h := ge_of_tendsto (FloorSemiring.tendsto_pow_div_factorial_atTop ((K : ℝ)*t))
    (Eventually.of_forall fun k => mild_difference_le hf hu hv hK k t ht p z)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end HYM080
