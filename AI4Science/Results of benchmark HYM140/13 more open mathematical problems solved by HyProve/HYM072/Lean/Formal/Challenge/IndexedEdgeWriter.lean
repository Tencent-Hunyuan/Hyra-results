import Formal.IndexedEdgeWriter

namespace HYM072.PortGridScan
open Encoding RegisterAction BitArithmetic Polynomial
variable {X : Type} [DecidableEq X]

theorem indexed_edge_program (out : X) (u v : WordExpr (Reg X)) : ∃ a : Action (Reg X),∃ P : Polynomial ℕ,
    ∀ (b : X → Bits) (cnt : Bits) (f : ℕ → EdgeLabel) (B : ℕ),cnt.length≤B → value cnt≤B → (∀ i,(b i).length≤B) →
    (∀ j,j<value cnt → (f j).1≤B ∧ (f j).2≤B) →
    (∀ j,j<value cnt → let vals := fun i => value (edgeState b out f j i)
      u.eval vals=(f j).1 ∧ v.eval vals=(f j).2) →
    Runs a (state b cnt 0 0) (edgeState b out f (value cnt)) (P.eval B) := by
  sorry

end HYM072.PortGridScan
