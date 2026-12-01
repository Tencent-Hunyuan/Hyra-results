module

public import HYM092.ModeData
public import HYM092.GreenDefs
public import Mathlib.Tactic

/-! Exact Fourier coefficients of the finite asymptotic seed on the
half-cylinder, their derivatives, and summable majorants for the resulting
forcing. The mode numbered k has frequency 2k+1. -/

@[expose] public section
noncomputable section
open Set
namespace HYM092.Cylinder

def seedA : ℕ → ℝ
  | 0 => 1
  | _ + 1 => 0

def seedB : ℕ → ℝ
  | 0 => -1
  | 1 => 1/2
  | _ + 2 => 0

def seedC : ℕ → ℝ
  | 0 => 0
  | 1 => -13/8
  | 2 => 1/12
  | _ + 3 => 0

def seedQ (k : ℕ) (t : ℝ) := amplitude (seedA k) (seedB k) (seedC k) t
def seedQ₁ (k : ℕ) (t : ℝ) := amplitude₁ (seedB k) (seedC k) t
def seedQ₂ (k : ℕ) (t : ℝ) := amplitude₂ (seedB k) (seedC k) t

def residual₃ : ℕ → ℝ
  | 0 => -27/2
  | 1 => 88/3
  | 2 => -61/6
  | 3 => 1/3
  | _ + 4 => 0

def residual₄ : ℕ → ℝ
  | 0 => 143/4
  | 1 => -104/3
  | 2 => 215/12
  | 3 => -1/2
  | _ + 4 => 0

def residualCoeff (k : ℕ) (t : ℝ) : ℝ := t⁻¹^3 * (residual₃ k + residual₄ k*t⁻¹)

theorem seed_eqn₀ (t : ℝ) :
    diagTerm t 1 (seedQ 0 t) (seedQ₁ 0 t) (seedQ₂ 0 t) +
      downTerm t 1 (seedQ 0 t) (seedQ₁ 0 t) + downTerm t 3 (seedQ 1 t) (seedQ₁ 1 t)
      = residualCoeff 0 t := by
  simp only [diagTerm, downTerm, seedQ, seedQ₁, seedQ₂, seedA, seedB, seedC,
    amplitude, amplitude₁, amplitude₂, residualCoeff, residual₃, residual₄, div_eq_mul_inv, inv_pow]
  ring

theorem seed_eqnSucc (k : ℕ) (t : ℝ) :
    diagTerm t (freq (k+1)) (seedQ (k+1) t) (seedQ₁ (k+1) t) (seedQ₂ (k+1) t) +
      upTerm t (freq k) (seedQ k t) (seedQ₁ k t) +
      downTerm t (freq (k+2)) (seedQ (k+2) t) (seedQ₁ (k+2) t) = residualCoeff (k+1) t := by
  rcases k with _ | ⟨_ | ⟨_ | k⟩⟩ <;>
    norm_num [diagTerm, upTerm, downTerm, seedQ, seedQ₁, seedQ₂, seedA, seedB, seedC,
      amplitude, amplitude₁, amplitude₂, residualCoeff, residual₃, residual₄, freq,
      div_eq_mul_inv, inv_pow] <;> ring

theorem seedQ_deriv (k : ℕ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (seedQ k) (seedQ₁ k t) t :=
  amplitude_deriv (seedA k) (seedB k) (seedC k) t ht

theorem seedQ₁_deriv (k : ℕ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (seedQ₁ k) (seedQ₂ k t) t :=
  amplitude₁_deriv (seedB k) (seedC k) t ht

theorem seedQ_cont {T : ℝ} (hT : 1 ≤ T) (k : ℕ) : ContinuousOn (seedQ k) (Ioi T) :=
  fun t ht => (seedQ_deriv k (by have : T < t := ht; linarith)).continuousAt.continuousWithinAt

theorem seedQ₁_cont {T : ℝ} (hT : 1 ≤ T) (k : ℕ) : ContinuousOn (seedQ₁ k) (Ioi T) :=
  fun t ht => (seedQ₁_deriv k (by have : T < t := ht; linarith)).continuousAt.continuousWithinAt

theorem seedQ₂_cont {T : ℝ} (hT : 1 ≤ T) (k : ℕ) : ContinuousOn (seedQ₂ k) (Ioi T) := by
  intro t h
  have ht : t ≠ 0 := by have : T < t := h; linarith
  exact (show ContinuousAt (seedQ₂ k) t by unfold seedQ₂ amplitude₂; fun_prop).continuousWithinAt

theorem residualCoeff_cont {T : ℝ} (hT : 1 ≤ T) (k : ℕ) : ContinuousOn (residualCoeff k) (Ici T) := by
  intro t h
  have ht : t ≠ 0 := by have : T ≤ t := h; linarith
  exact (show ContinuousAt (residualCoeff k) t by unfold residualCoeff; fun_prop).continuousWithinAt

theorem residualCoeff_bound {T : ℝ} (hT : 1 ≤ T) (k : ℕ) :
    SourceBound T (|residual₃ k| + |residual₄ k|) (residualCoeff k) := by
  intro t ht
  have h1 : 1 ≤ t := hT.trans ht
  have hpos : 0 < t := zero_lt_one.trans_le h1
  have hi : |t⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr hpos)]; exact inv_le_one_of_one_le₀ h1
  calc
    t^3 * |residualCoeff k t| = |residual₃ k + residual₄ k*t⁻¹| := by
      rw [residualCoeff, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hpos) 3), ← mul_assoc,
        ← mul_pow, mul_inv_cancel₀ hpos.ne']
      simp
    _ ≤ |residual₃ k| + |residual₄ k*t⁻¹| := abs_add_le .. 
    _ ≤ _ := by rw [abs_mul]; exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hi)

def seedResidualMajorant (k : ℕ) : ℝ :=
  freq (k+1) * (|residual₃ (k+1)| + |residual₄ (k+1)|)

theorem seedResidualMajorant_nonneg (k : ℕ) : 0 ≤ seedResidualMajorant k := by
  unfold seedResidualMajorant freq
  positivity

theorem seedResidualMajorant_summable : Summable seedResidualMajorant := by
  apply summable_of_ne_finset_zero (s := Finset.range 3)
  intro k hk
  have h : 3 ≤ k := le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simp [seedResidualMajorant, residual₃, residual₄, Nat.add_comm 3 k]

theorem seedResidualHigh_bound {T : ℝ} (hT : 1 ≤ T) (k : ℕ) :
    SourceBound T (seedResidualMajorant k) (fun t => freq (k+1)*residualCoeff (k+1) t) := by
  intro t ht
  have hn : 0 ≤ freq (k+1) := by unfold freq; positivity
  rw [abs_mul, abs_of_nonneg hn, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (residualCoeff_bound hT (k+1) t ht) hn

/-- Multiplying the three time coefficients by t removes the worst
decay, leaving polynomials in s=1/t on the unit interval. -/
private theorem amplitude_uniform (b c : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    |t * amplitude 0 b c t| ≤ |b|+|c| ∧
    |t * amplitude₁ b c t| ≤ |b|+2*|c| ∧
    |t * amplitude₂ b c t| ≤ 2*|b|+6*|c| := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  have hi : |t⁻¹| ≤ 1 := by simpa [abs_of_pos (inv_pos.mpr hp)] using inv_le_one_of_one_le₀ ht
  have hpow (n : ℕ) : |t⁻¹ ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hi
  have hmul (a : ℝ) (n : ℕ) : |a * t⁻¹^n| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hpow n)
  have eq₀ : t * amplitude 0 b c t = b + c*t⁻¹^1 := by
    unfold amplitude; field_simp; ring
  have eq₁ : t * amplitude₁ b c t = (-b)*t⁻¹^1 - (2*c)*t⁻¹^2 := by
    unfold amplitude₁; field_simp
  have eq₂ : t * amplitude₂ b c t = (2*b)*t⁻¹^2 + (6*c)*t⁻¹^3 := by
    unfold amplitude₂; field_simp
  rw [eq₀,eq₁,eq₂]
  refine ⟨(abs_add_le ..).trans (add_le_add le_rfl (hmul c 1)), ?_, ?_⟩
  · refine (abs_sub _ _).trans ?_
    simpa only [abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num)] using
      add_le_add (hmul (-b) 1) (hmul (2*c) 2)
  · refine (abs_add_le ..).trans ?_
    simpa only [abs_mul,abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num),
      abs_of_nonneg (show 0 ≤ (6:ℝ) by norm_num)] using add_le_add (hmul (2*b) 2) (hmul (6*c) 3)

def seedHighMajorant (k : ℕ) : ℝ :=
  let n := freq (k+1)
  let b := |seedB (k+1)|
  let c := |seedC (k+1)|
  n^2*(b+c)+n*(b+2*c)+(2*b+6*c)

theorem seedHighMajorant_nonneg (k : ℕ) : 0 ≤ seedHighMajorant k := by
  unfold seedHighMajorant freq
  positivity

theorem seedHighMajorant_summable : Summable seedHighMajorant := by
  apply summable_of_ne_finset_zero (s := Finset.range 2)
  intro k hk
  have h : 2 ≤ k := le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simp [seedHighMajorant, seedB, seedC, Nat.add_comm 2 k]

theorem seed_highBound {t : ℝ} (ht : 1 ≤ t) (k : ℕ) :
    t*(freq (k+1)^2*|seedQ (k+1) t| + freq (k+1)*|seedQ₁ (k+1) t|
      + |seedQ₂ (k+1) t|) ≤ seedHighMajorant k := by
  let n := freq (k+1)
  let b := seedB (k+1)
  let c := seedC (k+1)
  have hn : 0 ≤ n := by dsimp [n,freq]; positivity
  have h := amplitude_uniform b c ht
  calc
    _ = n^2*|t*amplitude 0 b c t| + n*|t*amplitude₁ b c t| + |t*amplitude₂ b c t| := by
      simp only [seedQ,seedQ₁,seedQ₂,seedA,abs_mul,abs_of_nonneg (zero_le_one.trans ht)]
      dsimp only [n,b,c]
      ring
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.1 (sq_nonneg _))
                  (mul_le_mul_of_nonneg_left h.2.1 hn)) h.2.2

theorem seed_lowBound {t : ℝ} (ht : 1 ≤ t) :
    t*(|seedQ 0 t-1| + |seedQ₁ 0 t|) ≤ 2 := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  have e : seedQ 0 t-1 = -t⁻¹ := by simp [seedQ,seedA,seedB,seedC,amplitude]
  have e' : seedQ₁ 0 t = t⁻¹^2 := by simp [seedQ₁,seedB,seedC,amplitude₁]
  rw [e,e',abs_neg,abs_of_pos (inv_pos.mpr hp),abs_of_pos (pow_pos (inv_pos.mpr hp) 2)]
  calc
    t*(t⁻¹ + t⁻¹^2) = 1+t⁻¹ := by field_simp
    _ ≤ 2 := by linarith [inv_le_one_of_one_le₀ ht]

end HYM092.Cylinder
