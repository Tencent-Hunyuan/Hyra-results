import Formal.UnitGap
import Formal.Proof.GraphReduction
import Formal.Proof.WeightedTheorem
import Formal.Proof.OccurrenceCertificate
import Mathlib.Tactic
namespace HYM072
open Encoding Polynomial

theorem polynomial_table_evaluation (S : ℚ[X]) (n : ℕ) :
    evalCoeffs (coefficientTable S) n=S.eval (n:ℚ) := by
  rw [eval_eq_sum_range,← Fin.sum_univ_eq_sum_range]; rfl

theorem weighted_to_unit_gap (R : ℚ[X]) (coeff : nonnegativeCoeffs R) (pB pG : ℕ→ℝ) (rb : ℕ→ℚ)
    (B : ℕ) (hB : 0<B) (hp : Monotone pG) (hb : ∀ n,pB n≤rb n) (hb0 : ∀ n,0≤rb n)
    (hg : ∀ n : ℕ,0<n → max 1 ((4/3)*pG n)≤(↑(R.eval (n:ℚ)):ℝ)) (w : Bits) :
    let rg := fun n : ℕ => R.eval (n:ℚ)
    let c := coefficientTable (targetPolynomial R)
    let out := weightedToUnit rb rg B c w
    ∃ y, graphField.decode out=some y ∧ legalGraph y ∧ 1≤y.2.2.2.value-y.2.2.1.value ∧
      ∀ z, weightedField.decode w=some z → WeightedPromise pB pG w.length z →
        (weightedEnergy z≤z.2.2.2.1.value → wireGraphEnergy fixedInteraction y≤y.2.2.1.value) ∧
        ((z.2.2.2.2.value:ℝ)≤weightedEnergy z → (y.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction y) := by
  let rg := fun n : ℕ => R.eval (n:ℚ)
  let S := targetPolynomial R
  let c := coefficientTable S
  let K := max 1 ⌈∑ i,c i⌉₊
  let v := rawExpansion rb rg B w
  let z := rawOccurrenceGraph rg v
  have pos (n : ℕ) (hn : 0<n) : 1≤rg n := by
    have val := (le_max_left (1:ℝ) ((4/3)*pG n)).trans (hg n hn); exact_mod_cast val
  have nn (n : ℕ) : 0≤rg n := by
    dsimp [rg]; rw [eval_eq_sum_range]; exact Finset.sum_nonneg fun i _ => mul_nonneg (coeff _) (by positivity)
  have sc := (occurrence_polynomial_coefficients R coeff).2
  have table (n : ℕ) := polynomial_table_evaluation S n
  have cc (i : Fin (S.natDegree+1)) : 0≤c i := sc i.val
  have kk : (∑ i,c i)/1≤(K:ℚ) := by
    rw [div_one]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_max_right ..))
  have sz (n : ℕ) (hn : 0<n) : 0 < evalCoeffs c n := by
    rw [table]; change 0<(targetPolynomial R).eval (n:ℚ)
    rw [target_polynomial_value]; unfold occurrenceTarget scaleDominator
    have hn' : (0:ℚ)<n := by exact_mod_cast hn
    have hr : 0<R.eval (n:ℚ) := zero_lt_one.trans_le (pos n hn)
    positivity
  obtain ⟨_,y,read,legal,gap,correct⟩ := occurrence_wire_certificate R coeff pos v
  have positive := (graph_size_fields z y read).1
  have gg : 1/evalCoeffs c z.length≤y.2.2.2.value-y.2.2.1.value := by rw [table]; exact gap
  have herm : fixedInteraction.IsHermitian := by rw [← palette_is_fixed]; apply palette_hermitian
  obtain ⟨rd,leg,_,yes,no,one,_⟩ := graph_reduction_promised c cc K 1 (Nat.le_max_left ..) (by norm_num) kk
    fixedInteraction herm z y read legal (sz _ positive) gg
  refine ⟨_,rd,leg,by simpa using one,?_⟩
  intro x rx prom
  obtain ⟨_,all,step⟩ := weighted_reduction_correct pB pG rb rg B hB hp (fun n _ => hb n) hb0 nn hg
  obtain ⟨rw',_,fits,_,gap',_⟩ := step w x rx prom
  obtain ⟨occ,ro,lo⟩ := all w
  have same := Option.some.inj (ro.symm.trans rw')
  subst occ
  have occGap : 1/rg v.length≤(expandedWire x w.length).2.2.2.2.value-(expandedWire x w.length).2.2.2.1.value := by
    change 1/(rg v.length:ℝ)≤((expandedWire x w.length).2.2.2.2.value:ℝ)-((expandedWire x w.length).2.2.2.1.value:ℝ) at gap'
    exact_mod_cast gap'
  have chain := correct (expandedWire x w.length) rw' lo occGap
  have transfer := affine_preserves_decision _ _ _ fits
  exact ⟨fun h => yes (chain.2.1 (transfer.1 h)),fun h => no (chain.2.2 (transfer.2 h))⟩
end HYM072
