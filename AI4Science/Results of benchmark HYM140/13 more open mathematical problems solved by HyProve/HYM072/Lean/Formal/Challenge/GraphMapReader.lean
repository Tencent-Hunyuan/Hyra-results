import Formal.GraphMapReader

namespace HYM072.PolynomialMaps
open Encoding Polynomial

theorem graph_qubits_map : Maps graphFormat natural Prod.fst := by
  sorry


theorem graph_count_map : Maps graphFormat natural (fun z => z.2.1.length) := by
  sorry


theorem graph_source_map : Maps graphFormat raw (fun z => graphSuffix z 0) := by
  sorry


theorem graph_count_small : Small graphFormat (fun z => z.2.1.length) := by
  sorry


theorem graph_cursor_map {A : Format} {q : A.Val→GraphWire} (Q : Maps A graphFormat q)
    {j : A.Val→ℕ} (J : Maps A natural j) (limit : ∀ x,j x≤(q x).2.1.length) :
    Maps A raw (fun x => graphSuffix (q x) (j x)) := by
  sorry

end HYM072.PolynomialMaps
