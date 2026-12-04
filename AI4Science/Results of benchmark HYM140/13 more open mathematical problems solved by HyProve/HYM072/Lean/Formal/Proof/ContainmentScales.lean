import Formal.ContainmentScales
import Formal.Proof.Scale
import Formal.Proof.Thresholds
import Formal.Proof.LocalRounding
import Mathlib.Tactic
namespace HYM072

theorem gamma_power (N K : ℕ) (hn : 0<N) (hk : 0<K) :
    64*N*K≤2^gammaExponent N K ∧ 2^gammaExponent N K<128*N*K := by
  let m := 64*N*K
  have hm : 1<m := by dsimp [m]; nlinarith only [Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hn.ne' hk.ne')]
  have lo := Nat.le_pow_clog (by decide : 1<2) m
  have hi := Nat.pow_pred_clog_lt_self (by decide : 1<2) hm
  change m≤2^Nat.clog 2 m ∧ _
  refine ⟨lo,?_⟩
  change 2^Nat.clog 2 m<128*N*K
  cases h : Nat.clog 2 m with
  | zero => simp [h] at lo; omega
  | succ k =>
    simp [h] at hi
    rw [pow_succ]
    have eq : 128*N*K=m*2 := by dsimp [m]; ring
    rw [eq]; omega

theorem fixed_length_thresholds (Q : ℕ→ℚ) (K N : ℕ) (hk : 0<K) (hn : 0<N) (hq : 1≤Q N) :
    let p := lengthThresholds Q K N
    1/2≤p.1 ∧ p.1<p.2 ∧ p.2≤1 ∧ 1/(2048*(K:ℚ)*N*Q N)≤p.2-p.1 := by
  obtain ⟨lo,hi⟩ := gamma_power N K hn hk
  simp only [lengthThresholds,max_eq_right (show 1≤N by omega)]
  exact size_only_thresholds N (Q N) _ K hn hq (by exact_mod_cast hk) (by exact_mod_cast lo) (by exact_mod_cast hi)

theorem selector_probability (M : ℕ) (hm : 0<M) :
    let d := 2^selectorWidth M
    M≤d ∧ d≤2*M ∧ (1/2:ℚ)≤M/(d:ℚ) ∧ (M:ℚ)/d≤1 := by
  have lo := Nat.le_pow_clog (by decide : 1<2) M
  have upper : 2^selectorWidth M≤2*M := by
    by_cases one : M=1
    · simp [one,selectorWidth]
    · have hi := Nat.pow_pred_clog_lt_self (by decide : 1<2) (show 1<M by omega)
      cases h : Nat.clog 2 M with
      | zero => simp [h] at lo; omega
      | succ k =>
        rw [selectorWidth,h,max_eq_right (by omega : 1≤k+1),pow_succ]
        simp [h] at hi; omega
  have lower := lo.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_max_right 1 (Nat.clog 2 M)))
  let d := 2^selectorWidth M
  have pp : 0<(d:ℚ) := by dsimp [d]; positivity
  refine ⟨lower,upper,(le_div_iff₀ pp).mpr ?_,(div_le_one₀ pp).mpr (by exact_mod_cast lower)⟩
  have c : (d:ℚ)≤2*M := by exact_mod_cast upper
  linarith

theorem verifier_precision (N M K : ℕ) (hn : 0<N) (hm : 0<M) (hk : 0<K) (g : ℚ) (hg : 0<g) :
    let u := entryPrecision N M K g
    let v := midpointPrecision g
    let e := 1/(2:ℚ)^u
    4*N*e≤K ∧ 128*M*e≤g ∧ 1/(2*(2:ℚ)^v)<g/256 := by
  let u := entryPrecision N M K g
  let v := midpointPrecision g
  have kpos : (0:ℚ)<K := by exact_mod_cast hk
  have cap := (tolerance_power_bounds (1+max (4*N/(K:ℚ)) (128*M/g))).1
  have mx := le_max_left (4*N/(K:ℚ)) (128*M/g)
  have my := le_max_right (4*N/(K:ℚ)) (128*M/g)
  have x : 4*N/(K:ℚ)≤(2:ℚ)^u := by dsimp [u,entryPrecision]; linarith
  have y : 128*M/g≤(2:ℚ)^u := by dsimp [u,entryPrecision]; linarith
  have z := (tolerance_power_bounds (1+128/g)).1
  have mid : 128/g<(2:ℚ)^v := by dsimp [v,midpointPrecision]; linarith
  have p := (div_le_iff₀ kpos).mp x
  have q := (div_le_iff₀ hg).mp y
  have r := (div_lt_iff₀ hg).mp mid
  dsimp only
  change 4*N*(1/(2:ℚ)^u)≤K ∧ 128*M*(1/(2:ℚ)^u)≤g ∧ 1/(2*(2:ℚ)^v)<g/256
  constructor
  · rw [mul_one_div,div_le_iff₀ (by positivity)]; nlinarith only [p]
  constructor
  · rw [mul_one_div,div_le_iff₀ (by positivity)]; nlinarith only [q]
  · field_simp; nlinarith only [r]
end HYM072
