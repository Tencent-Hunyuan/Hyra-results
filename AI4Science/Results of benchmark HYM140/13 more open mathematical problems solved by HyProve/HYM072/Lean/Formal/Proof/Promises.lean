import Formal.Promises
import Mathlib.Tactic

namespace HYM072
open Filter Polynomial

theorem replication_gap {r : ℕ} (c : Fin (r+1) → ℚ) (hc : ∀ i, 0 ≤ c i)
    (γ g : ℚ) (hγ : 0 < γ) (K L : ℕ) (hK : (∑ i, c i)/γ ≤ K)
    (hS : 0 < evalCoeffs c L) (hg : 1/evalCoeffs c L ≤ g) :
    1/γ ≤ (copyCount K r L : ℚ)*g := by
  have hpd : evalCoeffs c L ≤ (∑ i, c i)*(1+(L : ℚ))^r := by
    rw [evalCoeffs, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hc i)
    calc
      (L : ℚ)^i.val ≤ (1+(L : ℚ))^i.val := by gcongr; linarith
      _ ≤ (1+(L : ℚ))^r := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℚ) L]) (by omega)
  have hsc : (∑ i, c i) ≤ (K : ℚ)*γ := (div_le_iff₀ hγ).mp hK
  have hprod := mul_le_mul_of_nonneg_right hsc (show 0 ≤ (1+(L : ℚ))^r by positivity)
  have hratio : 1 ≤ g*evalCoeffs c L := (div_le_iff₀ hS).mp hg
  have hgpos : 0 ≤ g := (by positivity : (0 : ℚ) ≤ 1/evalCoeffs c L).trans hg
  rw [div_le_iff₀ hγ, copyCount]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (hpd.trans hprod) hgpos]

theorem target_dominates_leading {d : ℕ} (c : Fin (d+1) → ℚ)
    (hn : ∀ i, 0 ≤ c i) (L : ℕ) (hL : 1 ≤ L) :
    c (Fin.last d) ≤ evalCoeffs c L := by
  have hq : (1 : ℚ) ≤ L := by exact_mod_cast hL
  calc
    _ ≤ c (Fin.last d) * (L : ℚ) ^ (Fin.last d).val :=
      le_mul_of_one_le_right (hn _) (one_le_pow₀ hq)
    _ ≤ _ := Finset.single_le_sum (f := fun i : Fin (d+1) => c i * (L : ℚ)^i.val)
      (fun i _ => mul_nonneg (hn _) (by positivity)) (Finset.mem_univ _)

theorem instancewise_gap_iff (g : ℚ) :
    (∃ P : ℕ, 0 < P ∧ 1/(P : ℚ) ≤ g) ↔ 0 < g := by
  constructor
  · rintro ⟨P, hp, hg⟩
    exact (by positivity : (0 : ℚ) < 1/P).trans_le hg
  · intro hg
    obtain ⟨P, hP⟩ := exists_nat_gt (1/g)
    have hpos : (0 : ℚ) < P := (by positivity : (0 : ℚ) < 1/g).trans hP
    refine ⟨P, Nat.cast_pos.mp hpos, (div_le_iff₀ hpos).mpr ?_⟩
    linarith [(div_lt_iff₀ hg).mp hP]

theorem fixed_hidden_gap_lower_bound (p : ℝ[X]) (hp : ∀ n : ℕ, 0 < n → 0 < p.eval (n : ℝ)) :
    ∃ γ : ℚ, 0 < γ ∧ ∀ n : ℕ, 0 < n → (γ : ℝ) ≤ p.eval (n : ℝ) := by
  have prefixBound (k : ℕ) : ∃ q : ℚ, 0 < q ∧ ∀ n : ℕ, 0 < n → n ≤ k → (q : ℝ) ≤ p.eval (n : ℝ) := by
    induction k with
    | zero => exact ⟨1, by decide, by omega⟩
    | succ k ih =>
      obtain ⟨q, hq, h⟩ := ih
      obtain ⟨s, hs, hs'⟩ := exists_rat_btwn (hp (k+1) (by omega))
      refine ⟨min q s, lt_min hq (by exact_mod_cast hs), ?_⟩
      intro n hn hk
      rw [Rat.cast_min]
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact (min_le_right ..).trans hs'.le
      · exact (min_le_left ..).trans (h n hn (by omega))
  by_cases hd : 0 < p.degree
  · have ht := (p.abs_tendsto_atTop hd).comp tendsto_natCast_atTop_atTop
    obtain ⟨k, hk⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 1)
    obtain ⟨q, hq, h⟩ := prefixBound k
    refine ⟨min 1 q, lt_min one_pos hq, ?_⟩
    intro n hn
    rw [Rat.cast_min, Rat.cast_one]
    by_cases hnk : n ≤ k
    · exact (min_le_right ..).trans (h n hn hnk)
    · have hn' := hk n (by omega)
      change 1 ≤ |p.eval (n : ℝ)| at hn'
      rw [abs_of_pos (hp n hn)] at hn'
      exact (min_le_left ..).trans hn'
  · have heq := eq_C_of_degree_le_zero (le_of_not_gt hd)
    rw [heq] at hp ⊢
    simp only [eval_C] at hp ⊢
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (hp 1 (by decide))
    exact ⟨q, by exact_mod_cast hq, fun _ _ => hq'.le⟩

end HYM072
