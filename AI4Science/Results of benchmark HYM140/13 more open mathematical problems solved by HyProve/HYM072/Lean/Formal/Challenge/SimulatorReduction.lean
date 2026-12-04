import Formal.SimulatorReduction

namespace HYM072
namespace PromiseKarp
open Encoding Polynomial Turing ParserStage

theorem graph_wrapper_machine (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q) (s : Bits → GraphSimulation)
    (D : Polynomial ℕ) (sim : Simulator (fun w => (sourceData Q w).isSome=true) (fun w => (s w).bits)
      (fun w => D.eval (w.length+⌈1/simulatedGap Q w⌉₊))) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,
      (sourceData Q w=none → g w=emptyTarget) ∧ ∀ z,sourceData Q w=some z →
        ∃ a b : Fraction, a.value=(s w).offset.value+(s w).scale.value*z.2.2.2.1.value+(s w).error.value ∧
          b.value=(s w).offset.value+(s w).scale.value*z.2.2.2.2.value-(s w).error.value ∧
          g w=graphField.write ((s w).qubits+(w++(s w).bits).length,(s w).edges,a,b) := by
  sorry


theorem graph_wrapper_promise (P A : Polynomial ℚ) (pc : nonnegativeCoeffs P) (ac : nonnegativeCoeffs A) :
    nonnegativeCoeffs (wrapperPromise P A) ∧ ∀ n : ℕ,1≤(wrapperPromise P A).eval (n:ℚ) := by
  sorry


theorem occurrence_simulator_many_one (P A : Polynomial ℚ) (pc : nonnegativeCoeffs P) (ac : nonnegativeCoeffs A)
    (pp : ∀ n : ℕ,0<n → 0<P.eval (n:ℚ)) (ap : ∀ n : ℕ,0<n → 0<A.eval (n:ℚ))
    (h : Interaction) (herm : h.IsHermitian) (E : OccWire → ℝ) (s : Bits → GraphSimulation) (D : Polynomial ℕ)
    (sim : Simulator (fun w => (sourceData P w).isSome=true) (fun w => (s w).bits)
      (fun w => D.eval (w.length+⌈1/simulatedGap P w⌉₊)))
    (spec : ∀ w z, sourceData P w=some z →
      (s w).models h (E z) (z.2.2.2.2.value-z.2.2.2.1.value) (A.eval (w.length:ℚ))) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,
      ∃ y : GraphWire,graphField.decode (g w)=some y ∧ legalGraph y ∧
        1/(wrapperPromise P A).eval ((g w).length:ℚ)≤y.2.2.2.value-y.2.2.1.value ∧
        (sourceData P w=none → g w=emptyTarget) ∧ ∀ z, sourceData P w=some z →
          w.length≤(g w).length ∧ (E z≤z.2.2.2.1.value → wireGraphEnergy h y≤y.2.2.1.value) ∧
          ((z.2.2.2.2.value:ℝ)≤E z → (y.2.2.2.value:ℝ)≤wireGraphEnergy h y) := by
  sorry

end PromiseKarp
end HYM072
