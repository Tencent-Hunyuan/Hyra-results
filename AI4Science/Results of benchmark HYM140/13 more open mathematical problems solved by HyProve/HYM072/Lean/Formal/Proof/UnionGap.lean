import Model
import Formal.Promises
import Formal.Proof.RawBoundary
import Mathlib.Tactic
namespace HYM072
open Polynomial

private theorem polynomial_dominator (p : ℝ[X]) :
    ∃ C d : ℕ, ∀ n : ℕ, |p.eval (n:ℝ)| ≤ C*((n:ℝ)+1)^d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C,d,hC⟩ := hp
    obtain ⟨K,e,hK⟩ := hq
    use C+K,max d e
    intro n
    have h₁ : ((n:ℝ)+1)^d ≤ ((n:ℝ)+1)^max d e := pow_le_pow_right₀ (by linarith [show (0:ℝ) ≤ n by positivity]) (le_max_left ..)
    have h₂ : ((n:ℝ)+1)^e ≤ ((n:ℝ)+1)^max d e := pow_le_pow_right₀ (by linarith [show (0:ℝ) ≤ n by positivity]) (le_max_right ..)
    rw [eval_add,Nat.cast_add,add_mul]
    exact (abs_add_le ..).trans (add_le_add ((hC n).trans (by gcongr)) ((hK n).trans (by gcongr)))
  | monomial d x =>
    use ⌈|x|⌉₊,d
    intro n
    rw [eval_monomial,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^d)]
    exact mul_le_mul (Nat.le_ceil _) (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)

theorem no_fixed_polynomial_for_union (p : ℝ[X]) (pPos : ∀ n : ℕ, 0<n → 0<p.eval (n:ℝ)) :
    ∃ k : ℕ, (gap k : ℝ) < 1/p.eval ((source k).length:ℝ) := by
  by_contra! h
  obtain ⟨C,d,hd⟩ := polynomial_dominator p
  apply lemma23_noRawPolynomialOutput
  use C+1,max d 1
  intro k
  let n := (source k).length
  have hg : 0 < p.eval (n:ℝ) := pPos n (by dsimp [n]; rw [(emptyGraph_lengths _).1]; omega)
  have hp := h k
  change 1/(p.eval (n:ℝ)) ≤ (gap k:ℝ) at hp
  have gapEq : (gap k : ℝ) = 1/(2:ℝ)^k := by simp [gap]
  rw [gapEq] at hp
  have hpow : (2:ℝ)^k ≤ p.eval (n:ℝ) := by simpa [one_div] using (div_le_div_iff₀ hg (show 0 < (2:ℝ)^k by positivity)).mp hp
  have hb : (2:ℕ)^k ≤ C*(n+1)^d := by
    exact_mod_cast hpow.trans ((le_abs_self _).trans (hd n))
  have lift : (n+1)^d ≤ (n+1)^max d 1 := Nat.pow_le_pow_right (by omega) (le_max_left ..)
  have hn : n ≤ (n+1)^max d 1 := (Nat.le_succ _).trans (by
    simpa using Nat.pow_le_pow_right (by omega : 0<n+1) (le_max_right d 1))
  rw [(emptyGraph_lengths _).2]
  change n+2^k ≤ (C+1)*(n+1)^max d 1
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_comm _ _ ▸ Nat.add_le_add (hb.trans (Nat.mul_le_mul_left C lift)) hn
end HYM072
