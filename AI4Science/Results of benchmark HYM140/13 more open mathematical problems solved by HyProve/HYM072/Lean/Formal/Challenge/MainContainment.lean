import Formal.MainContainment

namespace HYM072
open Encoding Polynomial PolynomialMaps DenseRows

theorem effective_stoquastic_containment (H : Matrix (Fin 4) (Fin 4) ℝ) (sy : ∀ i j,H i j=H j i)
    (off : ∀ i j,i≠j→H i j≤0) (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    (acc : ∀ k i j,|(approximatingValues q k i j:ℝ)-H i j|≤1/(2:ℝ)^k)
    (Q : ℚ[X]) (coef : nonnegativeCoeffs Q) (positive : ∀ n : ℕ,0<n→1≤Q.eval (n:ℚ)) :
    InStoqMA (sihProblem (interactionOf H) (fun n : ℕ => ((Q.eval (n:ℚ):ℚ):ℝ))) := by
  sorry


theorem stoqma_subpromise {A B : DecisionProblem} (h : ∀ s w,A s w→B s w) (v : InStoqMA B) : InStoqMA A := by
  sorry


theorem hidden_qubit_containment (H : Matrix (Fin 4) (Fin 4) ℝ) (sy : ∀ i j,H i j=H j i)
    (off : ∀ i j,i≠j→H i j≤0) (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    (acc : ∀ k i j,|(approximatingValues q k i j:ℝ)-H i j|≤1/(2:ℝ)^k) (P : ℝ[X]) :
    InStoqMA (qubitGapSIH (interactionOf H) P) := by
  sorry


theorem fixed_interaction_containment (Q : ℚ[X]) (coef : nonnegativeCoeffs Q)
    (positive : ∀ n : ℕ,0<n→1≤Q.eval (n:ℚ)) :
    InStoqMA (sihProblem fixedInteraction (fun n : ℕ => ((Q.eval (n:ℚ):ℚ):ℝ))) := by
  sorry


theorem fixed_unit_gap_completeness (bh : ∃ P : ℕ[X],StoqMAHard (generalIsingProblem P)) :
    StoqMAComplete (sihProblem fixedInteraction (fun _ => 1)) := by
  sorry

end HYM072
