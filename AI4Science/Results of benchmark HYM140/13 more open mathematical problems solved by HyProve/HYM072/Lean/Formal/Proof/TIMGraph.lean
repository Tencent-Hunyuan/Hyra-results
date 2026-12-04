import Formal.TIMGraph
import Formal.Proof.TIMPromise
import Mathlib.Tactic
namespace HYM072
open Encoding Polynomial

theorem linear_weight_to_graph (w : Bits) :
    ∃ y, graphField.decode (linearWeightToGraph w)=some y ∧ legalGraph y ∧ 1≤y.2.2.2.value-y.2.2.1.value ∧
      ∀ z, weightedField.decode w=some z → WeightedPromise (fun N => N) (fun N => N) w.length z →
        (weightedEnergy z≤z.2.2.2.1.value → wireGraphEnergy fixedInteraction y≤y.2.2.1.value) ∧
        ((z.2.2.2.2.value:ℝ)≤weightedEnergy z → (y.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction y) := by
  let R : ℚ[X] := C 2*X
  let S := targetPolynomial R
  let c := coefficientTable S
  have ev (n : ℕ) : R.eval (n:ℚ)=twiceLength n := by simp [R,twiceLength]
  have coeff : nonnegativeCoeffs R := by intro i; simp [R,coeff_C_mul,coeff_X]; split <;> norm_num
  have majorant (n : ℕ) (h : 0<n) : max 1 ((4/3:ℝ)*n) ≤ (↑(R.eval (n:ℚ)):ℝ) := by
    rw [ev]; unfold twiceLength; push_cast; have nn : (1:ℝ)≤n := by exact_mod_cast h
    apply max_le <;> linarith
  have all := weighted_to_unit_gap R coeff (fun N => N) (fun N => N) (fun N => N) 1
    (by decide) (fun a b h => Nat.cast_le.mpr h) (fun _ => by simp) (fun _ => by positivity) majorant w
  have target (n : ℕ) : evalCoeffs c n=occurrenceTarget twiceLength n := by
    rw [polynomial_table_evaluation,target_polynomial_value]; simp_rw [ev]
  have sum : (∑ i,c i)=occurrenceTarget twiceLength 1 := by simpa [evalCoeffs] using target 1
  have degree : S.natDegree=40 := by
    dsimp [S,targetPolynomial,scalePolynomial,R]
    compute_degree!
    all_goals norm_num [reductionScaleConstant]
  change ∃ y,graphField.decode (weightedToUnit (fun n => n) (fun n : ℕ => R.eval (n:ℚ)) 1 c w)=_ ∧ _ at all
  have alg : weightedToUnit (fun n => n) (fun n : ℕ => R.eval (n:ℚ)) 1 c w=linearWeightToGraph w := by
    unfold weightedToUnit linearWeightToGraph
    rw [funext ev,funext target,sum,degree]
  rw [alg] at all
  exact all

theorem general_TIM_to_unit_graph {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (a b : ℚ) (ab : a<b) :
    let E := matrixGround (timEven (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ))+timLongitudinal (fun i => (g i:ℝ)))
    ∃ y, graphField.decode (generalTIMToGraph J t g a b)=some y ∧ legalGraph y ∧
      1≤y.2.2.2.value-y.2.2.1.value ∧ (E≤a → wireGraphEnergy fixedInteraction y≤y.2.2.1.value) ∧
      ((b:ℝ)≤E → (y.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction y) := by
  let z := boundedTIMWire J t g a b
  obtain ⟨promise,yes,no,_⟩ := bounded_TIM_source J t g a b ab
  obtain ⟨y,decode,legal,gap,trans⟩ := linear_weight_to_graph (weightedField.write z)
  obtain ⟨yes',no'⟩ := trans z (decode_written weighted_codec _) promise
  exact ⟨y,decode,legal,gap,fun h => yes' (yes h),fun h => no' (no h)⟩
end HYM072
