import Formal.OccurrenceSize
import Formal.Proof.RawOccurrenceGraph
import Mathlib.Tactic
namespace HYM072
open Polynomial
variable {n m M : ℕ}

theorem occurrence_size_arguments (N : ℕ) (R : Polynomial ℕ) (g : ℚ) (hg : 0<g)
    (inv : 1/g≤(↑(R.eval N) : ℚ)) (hm : m≤N) (hM : M≤N) :
    let K := chainCount reductionScaleConstant N g
    let ε := portTolerance m M (chainScale K) g
    K≤(chainCountPoly R).eval N ∧ 1/ε≤(↑((inverseTolerancePoly R).eval N):ℚ) ∧
      portSizeArgument K ε≤(gridArgumentPoly R).eval N ∧ assemblyUses K m M≤(portCallsPoly R).eval N := by
  let K := chainCount reductionScaleConstant N g
  let L := chainScale K
  let ε := portTolerance m M L g
  let T := (chainCountPoly R).eval N
  let D := (inverseTolerancePoly R).eval N
  have kT : K≤T := by
    apply Nat.ceil_le.mpr
    simp only [T,chainCountPoly,eval_mul,eval_C,eval_X,eval_pow,eval_add,eval_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    gcongr
  have kRat : (K:ℚ)≤T := by exact_mod_cast kT
  have lT : L≤11*(T:ℚ) := by dsimp [L,chainScale]; linarith [Nat.cast_nonneg (α:=ℚ) T]
  have lpos : 0≤L := by dsimp [L,chainScale]; positivity
  have hcounts : (m:ℚ)+2*M+1≤3*N+1 := by
    have a : (m:ℚ)≤N := by exact_mod_cast hm
    have b : (M:ℚ)≤N := by exact_mod_cast hM
    linarith
  have dRat : 1/ε≤(D:ℚ) := by
    let x : ℚ := 2048*((m:ℚ)+2*M+1)*L^3*(1/g)
    change 1/(1/(2:ℚ)^tolerancePower x)≤_
    rw [one_div_one_div]
    apply (tolerance_power_bounds x).2.trans
    have cap : 2*x≤4096*(3*(N:ℚ)+1)*(11*(T:ℚ))^3*(↑(R.eval N) : ℚ) := by
      dsimp [x]
      rw [show (2:ℚ)*(2048*(m+2*(M:ℚ)+1)*L^3*(1/g))=4096*(m+2*(M:ℚ)+1)*L^3*(1/g) by ring]
      gcongr
    simp only [D,inverseTolerancePoly,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    change max 2 (2*x)≤2+4096*(3*(N:ℚ)+1)*(11*(T:ℚ))^3*(↑(R.eval N) : ℚ)
    exact max_le (by apply le_add_of_nonneg_right; positivity) (by linarith only [cap])
  refine ⟨kT,dRat,?_,?_⟩
  · apply Nat.ceil_le.mpr
    have ep : 0<ε := by dsimp [ε,portTolerance]; positivity
    have rat : 400/(ε/(K+1))=400*((K:ℚ)+1)*(1/ε) := by field_simp
    simp only [gridArgumentPoly,eval_add,eval_mul,eval_one,eval_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    rw [rat]
    change max 2 _ ≤ 2+400*((T:ℚ)+1)*(D:ℚ)
    apply max_le (by apply le_add_of_nonneg_right; positivity)
    calc
      _ ≤ 400*((T:ℚ)+1)*(D:ℚ) := by gcongr
      _ ≤ _ := by linarith
  · simp only [portCallsPoly,eval_add,eval_mul,eval_X,eval_ofNat,assemblyUses]
    gcongr
end HYM072
