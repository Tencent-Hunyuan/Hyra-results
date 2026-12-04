import Formal.GraphCodeWriter

namespace HYM072.PolynomialMaps
open Encoding PortableFormula Polynomial ParserStage

theorem restriction_map (A : Format) (P : A.Val→Prop) : Maps (restricted A P) A Subtype.val := by
  sorry


theorem legal_graph_writer (H : Matrix (Fin 4) (Fin 4) ℝ) (sy : ∀ i j,H i j=H j i)
    (off : ∀ i j,i≠j→H i j≤0) (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    (acc : ∀ k i j,|(approximatingValues q k i j:ℝ)-H i j|≤1/(2:ℝ)^k)
    (K : ℕ) (hk : 0<K) (bound : ∀ b,∑ a,|H a b|≤K) :
    Maps legalGraphFormat verifierFormat (fun z => graphCode (approximatingValues q) (graphField.write z.val).length K z.val) := by
  sorry


theorem raw_graph_circuit_writer (H : Matrix (Fin 4) (Fin 4) ℝ) (sy : ∀ i j,H i j=H j i)
    (off : ∀ i j,i≠j→H i j≤0) (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    (acc : ∀ k i j,|(approximatingValues q k i j:ℝ)-H i j|≤1/(2:ℝ)^k)
    (Q : ℚ[X]) (coef : nonnegativeCoeffs Q) (positive : ∀ n : ℕ,0<n→1≤Q.eval (n:ℚ)) :
    Maps raw verifierFormat (rawVerifier (approximatingValues q) (fun n => Q.eval (n:ℚ)) (matrixBound (approximatingValues q))) := by
  sorry

end HYM072.PolynomialMaps
