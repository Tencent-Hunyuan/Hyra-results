import Formal.StoqMA

namespace HYM072
open Encoding Circuit Polynomial DenseRows PinRows SignedTotals Turing

theorem verifier_encoding_injective : Function.Injective VerifierCode.bits := by
  sorry


theorem clean_work_acceptance (v : VerifierCode) (B : ℕ) (fit : v.Fits B) (x : EuclideanSpace ℂ (Spin (Fin v.witnesses))) :
    v.fullAcceptance x=v.acceptance x := by
  sorry


theorem hardness_of_bravyi_hastings (bh : ∃ P : ℕ[X],StoqMAHard (generalIsingProblem P)) :
    (∃ P : ℕ[X],StoqMAHard (positiveIsingProblem P)) ∧
    (∃ P : ℕ[X],StoqMAHard (weightedProblem P)) ∧ StoqMAHard (sihProblem fixedInteraction (fun _ => 1)) := by
  sorry

end HYM072
