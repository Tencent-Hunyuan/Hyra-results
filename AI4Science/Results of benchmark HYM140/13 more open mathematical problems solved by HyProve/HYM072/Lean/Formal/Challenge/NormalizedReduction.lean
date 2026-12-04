import Formal.NormalizedReduction

namespace HYM072
open Polynomial Turing Encoding

theorem normalize_graph_reduction (S T : ℚ[X]) (sc : nonnegativeCoeffs S) (tc : nonnegativeCoeffs T)
    (sn : S≠0) (tn : T≠0) (h : Interaction) (herm : h.IsHermitian) (yes no : Bits → Prop)
    (source : GraphReductionTo h (fun n => (S.eval (n:ℚ):ℚ)) yes no) :
    GraphReductionTo h (fun n => (T.eval (n:ℚ):ℚ)) yes no := by
  sorry


theorem normalize_hidden_graph_reduction (S : ℚ[X]) (sc : nonnegativeCoeffs S) (sn : S≠0)
    (T : ℝ[X]) (tp : ∀ n : ℕ,0<n → 0<T.eval (n:ℝ)) (h : Interaction) (herm : h.IsHermitian)
    (yes no : Bits → Prop) (source : GraphReductionTo h (fun n => (S.eval (n:ℚ):ℚ)) yes no) :
    GraphReductionTo h (fun n => T.eval (n:ℝ)) yes no := by
  sorry

namespace FamilyTag
open PromiseKarp

theorem family_reduction_to_target {s p : ℕ} (ops : Operators s p) (P J T : Polynomial ℚ)
    (pc : nonnegativeCoeffs P) (jc : nonnegativeCoeffs J) (tc : nonnegativeCoeffs T) (tn : T≠0)
    (pp : ∀ n : ℕ,0<n → 0<P.eval (n:ℚ)) (jp : ∀ n : ℕ,0<n → 0<J.eval (n:ℚ))
    (h : Interaction) (herm : h.IsHermitian) (simulator : Bits → GraphSimulation) (D : Polynomial ℕ)
    (sim : Simulator (fun w => (checked (numberedAlphabet s p) P w).isSome=true) (fun w => (simulator w).bits)
      (fun w => D.eval (w.length+⌈1/gapOf (numberedAlphabet s p) P w⌉₊)))
    (result : ∀ w z,checked (numberedAlphabet s p) P w=some z →
      (simulator w).models h (ops.energy z) (z.2.2.2.2.value-z.2.2.2.1.value) (J.eval (w.length:ℚ))) :
    GraphReductionTo h (fun n => (T.eval (n:ℚ):ℚ)) (yesWord ops P) (noWord ops P) := by
  sorry

end FamilyTag
end HYM072
