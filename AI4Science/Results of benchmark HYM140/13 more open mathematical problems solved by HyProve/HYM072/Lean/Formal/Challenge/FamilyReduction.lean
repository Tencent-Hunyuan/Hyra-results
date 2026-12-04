import Formal.FamilyReduction

namespace HYM072
namespace FamilyTag
open Encoding Polynomial Turing ParserStage PromiseKarp

theorem numbered_tag_encodes (i : Fin d) : (tagBytes d i).length=d ∧ unpack (tagBytes d i)=i := by
  sorry


theorem family_simulator_algorithm (A : Alphabet) (Q : Polynomial ℚ) (c : nonnegativeCoeffs Q)
    (s : Bits → GraphSimulation) (D : Polynomial ℕ)
    (sim : Simulator (fun w => (checked A Q w).isSome=true) (fun w => (s w).bits)
      (fun w => D.eval (w.length+⌈1/gapOf A Q w⌉₊))) :
    ∃ g : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,
      (checked A Q w=none → g w=emptyTarget) ∧ ∀ z,checked A Q w=some z →
      ∃ a b : Fraction,a.value=(s w).offset.value+(s w).scale.value*z.2.2.2.1.value+(s w).error.value ∧
        b.value=(s w).offset.value+(s w).scale.value*z.2.2.2.2.value-(s w).error.value ∧
        g w=graphField.write ((s w).qubits+(w++(s w).bits).length,(s w).edges,a,b) := by
  sorry


theorem family_occurrence_many_one {s p : ℕ} (ops : Operators s p) (P J : Polynomial ℚ)
    (pc : nonnegativeCoeffs P) (jc : nonnegativeCoeffs J) (pp : ∀ n : ℕ,0<n → 0<P.eval (n:ℚ))
    (jp : ∀ n : ℕ,0<n → 0<J.eval (n:ℚ)) (h : Interaction) (herm : h.IsHermitian)
    (simulator : Bits → GraphSimulation) (D : Polynomial ℕ)
    (sim : Simulator (fun w => (checked (numberedAlphabet s p) P w).isSome=true) (fun w => (simulator w).bits)
      (fun w => D.eval (w.length+⌈1/gapOf (numberedAlphabet s p) P w⌉₊)))
    (result : ∀ w z,checked (numberedAlphabet s p) P w=some z →
      (simulator w).models h (ops.energy z) (z.2.2.2.2.value-z.2.2.2.1.value) (J.eval (w.length:ℚ))) :
    ∃ g : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,∃ y : GraphWire,
      graphField.decode (g w)=some y ∧ legalGraph y ∧ 1/(wrapperPromise P J).eval ((g w).length:ℚ)≤y.2.2.2.value-y.2.2.1.value ∧
      (checked (numberedAlphabet s p) P w=none → g w=emptyTarget) ∧ ∀ z,checked (numberedAlphabet s p) P w=some z →
        w.length≤(g w).length ∧ (ops.energy z≤z.2.2.2.1.value → wireGraphEnergy h y≤y.2.2.1.value) ∧
        ((z.2.2.2.2.value:ℝ)≤ops.energy z → (y.2.2.2.value:ℝ)≤wireGraphEnergy h y) := by
  sorry

end FamilyTag
end HYM072
