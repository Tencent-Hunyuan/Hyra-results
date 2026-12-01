module

public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Summing the three neighbouring angular bands in ℓ¹. -/

@[expose] public section
noncomputable section
namespace HYM092.Cylinder

def previousBandMajor (c a : ℝ) (M : ℕ → ℝ) : ℕ → ℝ
  | 0 => 16384*a
  | k+1 => c*M k

def highMajor (T a : ℝ) (M : ℕ → ℝ) (k : ℕ) : ℝ :=
  (8192/T)*(M k + M (k+1)) + previousBandMajor (8192/T) a M k

theorem highMajor_nonneg {T a : ℝ} {M : ℕ → ℝ}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hM : ∀ k, 0 ≤ M k) (k : ℕ) :
    0 ≤ highMajor T a M k := by
  have hc : 0 ≤ (8192:ℝ)/T := div_nonneg (by positivity) hT
  have hp : 0 ≤ previousBandMajor (8192/T) a M k := by
    cases k with
    | zero => exact mul_nonneg (by positivity) ha
    | succ j => exact mul_nonneg hc (hM j)
  exact add_nonneg (mul_nonneg hc (add_nonneg (hM k) (hM (k+1)))) hp

theorem summable_previousBandMajor (a c : ℝ) {M : ℕ → ℝ} (hs : Summable M) :
    Summable (previousBandMajor c a M) :=
  (summable_nat_add_iff 1).mp (hs.mul_left c)

theorem summable_highMajor (T a : ℝ) {M : ℕ → ℝ} (hs : Summable M) :
    Summable (highMajor T a M) :=
  ((hs.add ((summable_nat_add_iff 1).mpr hs)).mul_left (8192/T)).add
    (summable_previousBandMajor a (8192/T) hs)

theorem highMajor_sum_le {T a : ℝ} {M : ℕ → ℝ} (hT : 0 ≤ T)
    (hM : ∀ k, 0 ≤ M k) (hs : Summable M) :
    (∑' k, highMajor T a M k) ≤ 16384*a + (24576/T)*(∑' k, M k) := by
  let c : ℝ := 8192/T
  have hc : 0 ≤ c := div_nonneg (by positivity) hT
  have hshift := (summable_nat_add_iff 1).mpr hs
  have hp := summable_previousBandMajor a c hs
  have hpre : (∑' k, previousBandMajor c a M k) = 16384*a+c*(∑' k,M k) := by
    rw [hp.tsum_eq_zero_add]
    change 16384*a+(∑' k, c*M k) = _
    rw [tsum_mul_left]
  have hu : (∑' k, M (k+1)) ≤ ∑' k, M k := by
    rw [hs.tsum_eq_zero_add]
    exact le_add_of_nonneg_left (hM 0)
  change (∑' k, (c*(M k + M (k+1)) + previousBandMajor c a M k)) ≤ _
  rw [(((hs.add hshift).mul_left c).tsum_add hp), tsum_mul_left, hs.tsum_add hshift, hpre]
  calc c*((∑' k, M k) + ∑' k, M (k+1)) + (16384*a+c*(∑' k,M k)) ≤
      c*((∑' k,M k)+(∑' k,M k)) + (16384*a+c*(∑' k,M k)) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) hc) le_rfl
    _ = _ := by dsimp [c]; ring

end HYM092.Cylinder
