module

public import HYM034.Foundation.Proofs.AnalyticDerivativeOrder

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- A degree-`k+1` multilinear diagonal gains `k` orders when applied to a
difference of two maps vanishing to first order. -/
theorem multilinear_diagonal_difference_order
    {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u v : E → F} {k n : ℕ} (p : F [×(k + 1)]→L[ℝ] G)
    (hu : u =O[𝓝 (0 : E)] (fun z => ‖z‖))
    (hv : v =O[𝓝 (0 : E)] (fun z => ‖z‖))
    (hd : (fun z => u z - v z) =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ n)) :
    (fun z => p (fun _ => u z) - p (fun _ => v z))
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (k + n)) := by
  have hb : (fun z => p (fun _ => u z) - p (fun _ => v z))
      =O[𝓝 (0 : E)] (fun z => (‖u z‖ + ‖v z‖) ^ k * ‖u z - v z‖) := by
    apply IsBigO.of_bound (‖p‖ * (k + 1))
    filter_upwards [] with z
    have hh := p.norm_image_sub_le (fun _ => u z) (fun _ => v z)
    simp only [Fintype.card_fin, Nat.add_sub_cancel, pi_norm_const, Pi.sub_def] at hh
    calc
      ‖p (fun _ => u z) - p (fun _ => v z)‖ ≤
          ‖p‖ * (k + 1) * (max ‖u z‖ ‖v z‖) ^ k * ‖u z - v z‖ := by
        simpa only [Nat.cast_add, Nat.cast_one] using hh
      _ ≤ ‖p‖ * (k + 1) * ((‖u z‖ + ‖v z‖) ^ k * ‖u z - v z‖) := by
        rw [← mul_assoc]
        gcongr
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          (le_add_of_nonneg_left (norm_nonneg _))
      _ = ‖p‖ * (k + 1) * ‖(‖u z‖ + ‖v z‖) ^ k * ‖u z - v z‖‖ := by
        rw [Real.norm_of_nonneg (by positivity)]
  have hsum : (fun z => ‖u z‖ + ‖v z‖) =O[𝓝 (0 : E)] (fun z => ‖z‖) :=
    hu.norm_left.add hv.norm_left
  exact hb.trans (by simpa only [pow_add] using (hsum.pow k).mul hd.norm_left)

/-- Substitution into an analytic function vanishing to order `m+1` improves
the order of a perturbation by `m`. The Taylor remainder is controlled in the
actual neighborhood, so this is not merely a formal power-series identity. -/
theorem analytic_higher_order_substitution
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E → F} {u v : E → E} {m n : ℕ}
    (ha : AnalyticAt ℝ H 0)
    (hH : H =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (m + 1)))
    (hu : u =O[𝓝 (0 : E)] (fun z => ‖z‖))
    (hv : v =O[𝓝 (0 : E)] (fun z => ‖z‖))
    (hd : (fun z => u z - v z) =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ n)) :
    (fun z => H (u z) - H (v z))
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (m + n)) := by
  obtain ⟨p, hp, hz⟩ := analytic_series_with_zero_lower_terms ha hH
  have hru := (hp.isBigO_sub_partialSum_pow (m + n)).comp_tendsto
    (hu.trans_tendsto tendsto_norm_zero)
  have hrv := (hp.isBigO_sub_partialSum_pow (m + n)).comp_tendsto
    (hv.trans_tendsto tendsto_norm_zero)
  have hru' := hru.trans (hu.norm_left.pow (m + n))
  have hrv' := hrv.trans (hv.norm_left.pow (m + n))
  have hsum : (fun z => p.partialSum (m + n) (u z) - p.partialSum (m + n) (v z))
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (m + n)) := by
    have hterms (j : ℕ) (_ : j ∈ Finset.range (m + n)) :
        (fun z => p j (fun _ => u z) - p j (fun _ => v z))
          =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (m + n)) := by
      by_cases hj : j < m + 1
      · simp only [hz j hj, zero_apply, sub_zero]
        exact isBigO_zero _ _
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        exact (multilinear_diagonal_difference_order (p (k + 1)) hu hv hd).trans
          (norm_pow_isBigO_of_le (by omega : m + n ≤ k + n))
    have h := IsBigO.sum (s := Finset.range (m + n)) hterms
    convert h using 1
    funext z
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_sub_distrib,
      Finset.sum_apply]
  convert (hru'.sub hrv').add hsum using 1
  funext z
  simp only [Function.comp_apply, zero_add]
  abel

end HYM034.Foundation.Construction
