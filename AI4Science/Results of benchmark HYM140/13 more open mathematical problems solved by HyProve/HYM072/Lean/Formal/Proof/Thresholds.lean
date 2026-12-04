import Formal.Thresholds
import Mathlib.Tactic
namespace HYM072

theorem size_only_thresholds (N : ℕ) (q Γ K : ℚ) (hN : 1 ≤ N)
    (hq : 1 ≤ q) (hK : 1 ≤ K) (lo : 64*N*K ≤ Γ) (hi : Γ < 128*N*K) :
    (1/2 : ℚ) ≤ 3/4 ∧ 3/4 < completeness q Γ ∧ completeness q Γ ≤ 1 ∧
      1/(2048*K*N*q) ≤ completeness q Γ - 3/4 := by
  have hn : (1:ℚ) ≤ N := by exact_mod_cast hN
  have hb : (1:ℚ) ≤ N*K := one_le_mul_of_one_le_of_one_le hn hK
  have hg : 1 ≤ Γ := by linarith
  have hd : (1:ℚ) ≤ q*Γ := one_le_mul_of_one_le_of_one_le hq hg
  have hq' : 0 < q := by linarith
  have hΓ : 0 < Γ := by linarith
  unfold completeness
  refine ⟨by norm_num, by linarith [show 0 < 1/(16*q*Γ) by positivity], ?_, ?_⟩
  · have h : 1/(16*q*Γ) ≤ (1:ℚ)/4 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith
  · rw [add_sub_cancel_left]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hi.le hq'.le]

theorem rounded_energy_midpoint {a b t e E : ℝ}
    (ht : |t-(a+b)/2| ≤ (b-a)/256) (he : |e-E| ≤ (b-a)/32) :
    (E ≤ a → 119*(b-a)/256 ≤ t-e) ∧ (b ≤ E → t-e ≤ -119*(b-a)/256) := by
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  obtain ⟨he1,he2⟩ := abs_le.mp he
  constructor <;> intro h <;> linarith

theorem selector_separation {a b t e E σ : ℝ} {q Γ : ℚ} (hq : 1 ≤ q) (hΓ : 0 < Γ)
    (hσ : 1/2 ≤ σ) (gap : 1/(q:ℝ) ≤ b-a)
    (ht : |t-(a+b)/2| ≤ (b-a)/256) (he : |e-E| ≤ (b-a)/32) :
    (E ≤ a → (completeness q Γ : ℝ) < selectorPeak σ Γ t e) ∧
    (b ≤ E → selectorPeak σ Γ t e ≤ 3/4) := by
  have hΓ' : (0:ℝ) < Γ := by exact_mod_cast hΓ
  have hq' : (0:ℝ) < q := by exact_mod_cast (show (0:ℚ) < q by linarith)
  have hg : 0 < b-a := lt_of_lt_of_le (by positivity) gap
  obtain ⟨yes,no⟩ := rounded_energy_midpoint ht he
  unfold selectorPeak completeness
  push_cast
  constructor
  · intro hy
    have h := mul_le_mul_of_nonneg_left (yes hy) (show 0 ≤ σ by linarith)
    have h' := mul_le_mul_of_nonneg_right hσ hg.le
    have h'' : 1/(16*(q:ℝ)) < σ*(t-e)/2 := by
      nlinarith [show 0 < 1/(q:ℝ) by positivity,
        show 1/(16*(q:ℝ)) = (1/(q:ℝ))/16 by ring]
    have hh := div_lt_div_of_pos_right h'' hΓ'
    convert add_lt_add_left hh (3/4 : ℝ) using 1 <;> ring
  · intro hn
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ σ/(2*(Γ:ℝ)) by positivity)
      (show t-e ≤ 0 by linarith [no hn])
    linarith

end HYM072
