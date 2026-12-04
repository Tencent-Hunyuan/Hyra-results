import Formal.MainContainment
import Formal.Proof.GraphCodeWriter
import Formal.Proof.UniformContainment
import Formal.Proof.FixedVerifier
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
open Encoding Polynomial PolynomialMaps DenseRows
/-- Theorem 1.5 with an actual polynomial-time gate writer and a separate
polynomial-time threshold algorithm on unary lengths. -/
theorem effective_stoquastic_containment (H : Matrix (Fin 4) (Fin 4) ℝ) (sy : ∀ i j,H i j=H j i)
    (off : ∀ i j,i≠j→H i j≤0) (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    (acc : ∀ k i j,|(approximatingValues q k i j:ℝ)-H i j|≤1/(2:ℝ)^k)
    (Q : ℚ[X]) (coef : nonnegativeCoeffs Q) (positive : ∀ n : ℕ,0<n→1≤Q.eval (n:ℚ)) :
    InStoqMA (sihProblem (interactionOf H) (fun n : ℕ => ((Q.eval (n:ℚ):ℚ):ℝ))) := by
  let approx := approximatingValues q
  let K := matrixBound approx
  obtain ⟨hk,_⟩ := effective_interaction_bound H approx acc
  exact containment_from_circuit_writer H sy off approx acc Q coef positive _ (raw_graph_circuit_writer H sy off q alg acc Q coef positive)
    (verifierResourcePoly Q K) (verifier_polynomial_resources approx Q K hk positive) (fun _ => rfl)

theorem stoqma_subpromise {A B : DecisionProblem} (h : ∀ s w,A s w→B s w) (v : InStoqMA B) : InStoqMA A := by
  obtain ⟨m,gen,th,time,P,D,sep,valid⟩ := v
  refine ⟨m,gen,th,time,P,D,sep,fun w => ?_⟩
  obtain ⟨sz,wd,uses,accept⟩ := valid w
  exact ⟨sz,wd,uses,fun s c d => ⟨fun yes => (accept s c d).1 (h true w yes),fun no => (accept s c d).2 (h false w no)⟩⟩

theorem hidden_qubit_containment (H : Matrix (Fin 4) (Fin 4) ℝ) (sy : ∀ i j,H i j=H j i)
    (off : ∀ i j,i≠j→H i j≤0) (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    (acc : ∀ k i j,|(approximatingValues q k i j:ℝ)-H i j|≤1/(2:ℝ)^k) (P : ℝ[X]) :
    InStoqMA (qubitGapSIH (interactionOf H) P) := by
  let S := realMajorant P
  let Q := S.map (Nat.castRingHom ℚ)
  have eval (n : ℕ) : Q.eval (n:ℚ)=(↑(S.eval n):ℚ) := by simp [Q,eval_map,eval₂_at_apply]
  have pos (n : ℕ) (_ : 0<n) : 1≤Q.eval (n:ℚ) := by rw [eval]; exact_mod_cast (real_polynomial_hardwire P n n le_rfl).1
  apply stoqma_subpromise _ (effective_stoquastic_containment H sy off q alg acc Q (fun _ => by simp [Q,coeff_map]) pos)
  intro s w hyp
  obtain ⟨z,read,legal,positive,gap,energy⟩ := hyp
  refine ⟨z,read,legal,?_,energy⟩
  have dom : P.eval (z.1:ℝ)≤((Q.eval (w.length:ℚ):ℚ):ℝ) := by
    rw [eval]; exact_mod_cast (real_polynomial_hardwire P _ _ (graph_size_fields _ _ read).2.1).2
  exact (one_div_le_one_div_of_le positive dom).trans gap

theorem fixed_interaction_containment (Q : ℚ[X]) (coef : nonnegativeCoeffs Q)
    (positive : ∀ n : ℕ,0<n→1≤Q.eval (n:ℚ)) :
    InStoqMA (sihProblem fixedInteraction (fun n : ℕ => ((Q.eval (n:ℚ):ℚ):ℝ))) := by
  let H : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (hStar i j:ℝ)
  let q := fun (_ : ℕ) (i j : Fin 4) => fractionOf (hStar i j)
  have alg : EntryAlgorithm q := fun i j => constant unaryFormat fractionFormat _
  have sy (i j : Fin 4) : H i j=H j i := by fin_cases i <;> fin_cases j <;> norm_num [H,hStar]
  have off (i j : Fin 4) (h : i≠j) : H i j≤0 := by fin_cases i <;> fin_cases j <;> norm_num [H,hStar] at *
  have acc (k i j) : |(approximatingValues q k i j:ℝ)-H i j|≤1/(2:ℝ)^k := by simp [q,H,approximatingValues,fractionOf_value]
  have eq : interactionOf H=fixedInteraction := by ext i j; simp [interactionOf,fixedInteraction,H,pairLabelsEquiv]
  rw [←eq]
  exact effective_stoquastic_containment H sy off q alg acc Q coef positive

/-- The cited Bravyi–Hastings hardness theorem is the stipulated external result. -/
theorem fixed_unit_gap_completeness (bh : ∃ P : ℕ[X],StoqMAHard (generalIsingProblem P)) :
    StoqMAComplete (sihProblem fixedInteraction (fun _ => 1)) := by
  refine ⟨?_,(hardness_of_bravyi_hastings bh).2.2⟩
  simpa only [eval_one,Rat.cast_one] using fixed_interaction_containment 1 (by intro i; simp [coeff_one]; split <;> norm_num) (by simp)
end HYM072
