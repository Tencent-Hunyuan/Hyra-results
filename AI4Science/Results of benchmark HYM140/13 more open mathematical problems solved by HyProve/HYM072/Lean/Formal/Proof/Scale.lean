import Formal.Scale
import Mathlib.Tactic
namespace HYM072

theorem chain_precision_bounds (C N : ℕ) (g R : ℚ) (hN : 1 ≤ N) (hg : 0 < g)
    (hR : 1/g ≤ R) :
    let K := chainCount C N g
    let L := 11*(K:ℚ)/2
    (C:ℚ)*N^10 ≤ L ∧ (C:ℚ)*N^10*(1/g) ≤ L ∧ 16*L^3 ≤ scaleDominator C N R := by
  let t : ℚ := 1/g
  let k := chainCount C N g
  let L := 11*(k:ℚ)/2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hn : (1:ℚ) ≤ N := by exact_mod_cast hN
  have hc : (0:ℚ) ≤ C := by positivity
  have hbase : 0 ≤ (C:ℚ)*N^10 := by positivity
  have h₁ : 1 ≤ (1+t)^3 := one_le_pow₀ (by linarith)
  have h₂ : t ≤ (1+t)^3 := by nlinarith [sq_nonneg t,show 0 ≤ t^3 by positivity]
  have hk : (C:ℚ)*N^10*(1+t)^3 ≤ k := Nat.le_ceil _
  have hL : (k:ℚ) ≤ L := by dsimp [L]; linarith [show (0:ℚ) ≤ k by positivity]
  refine ⟨(by change _ ≤ L; nlinarith [mul_le_mul_of_nonneg_left h₁ hbase]),
    (mul_le_mul_of_nonneg_left h₂ hbase).trans (hk.trans hL),?_⟩
  have hup : (k:ℚ) < (C:ℚ)*N^10*(1+t)^3+1 := Nat.ceil_lt_add_one (by positivity)
  have hu : (k:ℚ) ≤ ((C:ℚ)+1)*N^10*(1+R)^3 := by
    have hR' : 1 ≤ 1+R := by linarith
    have h₃ : (1+t)^3 ≤ (1+R)^3 := by gcongr
    have hn10 : (1:ℚ) ≤ (N:ℚ)^10 := one_le_pow₀ hn
    have h₄ := one_le_mul_of_one_le_of_one_le hn10 (one_le_pow₀ hR' (n:=3))
    nlinarith [mul_le_mul_of_nonneg_left h₃ hbase]
  have hl : L ≤ (11*((C:ℚ)+1)/2)*N^10*(1+R)^3 := by dsimp [L]; linarith
  change 16*L^3 ≤ _
  calc
    _ ≤ 16*((11*((C:ℚ)+1)/2)*N^10*(1+R)^3)^3 := by gcongr
    _ = _ := by unfold scaleDominator; ring

theorem budget_at_scale (C L m M g ε : ℝ) (hL : 0 < L) (hg : 0 < g)
    (h₁ : 1536*C*M ≤ g*L) (h₂ : 96*C*m*M ≤ g*L^2) (h₃ : 6*C*m^2*M^2 ≤ g*L^6)
    (hε : (m+2*M)*ε ≤ g/(2048*L^3)) :
    simulationError C L m M ε ≤ alpha L*g/16 := by
  have a : C*(M/L^4) ≤ g/(1536*L^3) := by
    field_simp; nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ L^3 by positivity)]
  have b : C*(alpha L*m*M/L^2) ≤ g/(1536*L^3) := by
    unfold alpha; field_simp
    nlinarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L^3 by positivity)]
  have c : C*((alpha L)^2*m^2*M^2/L^3) ≤ g/(1536*L^3) := by
    unfold alpha; field_simp
    nlinarith [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ L^3 by positivity)]
  unfold simulationError
  calc
    _ ≤ 3*(g/(1536*L^3))+g/(2048*L^3) := by linarith
    _ ≤ _ := by unfold alpha; field_simp; nlinarith

theorem gap_at_scale (a b β α : ℚ) :
    let η := α*(b-a)/16
    (β+α*b-η)-(β+α*a+η) = 7*α*(b-a)/8 := by dsimp only; ring

theorem tolerance_power_bounds (x : ℚ) :
    x ≤ (2:ℚ)^tolerancePower x ∧ (2:ℚ)^tolerancePower x ≤ max 2 (2*x) := by
  let n := ⌈x⌉₊
  let k := Nat.clog 2 n
  have hlo : x ≤ (2:ℚ)^k := (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) n)
  change x ≤ (2:ℚ)^max 1 k ∧ (2:ℚ)^max 1 k ≤ max 2 (2*x)
  cases hk : k with
  | zero => simp [hk] at hlo ⊢; linarith
  | succ m =>
    rw [max_eq_right (by omega : 1 ≤ m+1)]
    refine ⟨hk ▸ hlo,?_⟩
    have bound : (2:ℕ)^m < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
      (show m < k by omega)
    have hb : ((2^m : ℕ):ℚ) < x := Nat.lt_ceil.mp bound
    apply le_trans _ (le_max_right _ _)
    push_cast at hb
    rw [pow_succ]; linarith

theorem chain_budget_hypotheses (C L g m M N : ℝ) (hC : 0 ≤ C) (hg : 0 < g)
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hmN : m≤N) (hMN : M≤N) (hN : 1≤N) (hL : 1 ≤ L)
    (h : 1536*C*N^10*(1/g) ≤ L) :
    1536*C*M ≤ g*L ∧ 96*C*m*M ≤ g*L^2 ∧ 6*C*m^2*M^2 ≤ g*L^6 := by
  have bound : 1536*C*N^10 ≤ g*L := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hg] at h
    linarith
  have hp (d : ℕ) (hd : d ≤ 10) : N^d ≤ N^10 := pow_le_pow_right₀ hN hd
  have m₂ : m*M ≤ N^2 := (mul_le_mul hmN hMN hM (by linarith)).trans_eq (by ring)
  have m₄ : m^2*M^2 ≤ N^4 := by
    simpa [mul_pow,← pow_mul] using (pow_le_pow_left₀ (mul_nonneg hm hM) m₂ 2)
  have lift (d : ℕ) (hd : 1 ≤ d) : g*L ≤ g*L^d :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hL hd) hg.le
  refine ⟨?_,?_,?_⟩
  · calc
      1536*C*M ≤ 1536*C*N^10 := mul_le_mul_of_nonneg_left
        (hMN.trans (by simpa using hp 1 (by decide))) (by positivity)
      _ ≤ _ := bound
  · have hq := mul_le_mul_of_nonneg_left (m₂.trans (hp 2 (by decide))) hC
    nlinarith [lift 2 (by decide),mul_nonneg hC (show 0≤N^10 by positivity)]
  · have hq := mul_le_mul_of_nonneg_left (m₄.trans (hp 4 (by decide))) hC
    nlinarith [lift 6 (by decide),mul_nonneg hC (show 0≤N^10 by positivity)]
end HYM072
