import Formal.ScalarMaps

namespace HYM072.PolynomialMaps
open RegisterAction BitArithmetic Encoding Polynomial Turing
open Port (src one two)

theorem join_plain {A B C : Format} {f : A.Val→B.Val} {g : A.Val→C.Val} (F : Maps A B f) (G : Maps A C g) :
    Maps A (B.plain C) (fun x => (f x,g x)) := by
  sorry


theorem word_length (A : Format) : Maps A natural (fun x => (A.bits x).length) := by
  sorry


theorem number_parts (B : Format) :
    Maps (natural.plain B) natural Prod.fst ∧ Maps (natural.plain B) B Prod.snd := by
  sorry


theorem operation_map (op : Operation) : Maps (natural.plain natural) natural (fun z => op.apply z.1 z.2) := by
  sorry


theorem apply_operation {A : Format} (op : Operation) {f g : A.Val→ℕ}
    (F : Maps A natural f) (G : Maps A natural g) : Maps A natural (fun x => op.apply (f x) (g x)) := by
  sorry


theorem eval_word {A : Format} {I : Type} (e : WordExpr I) (v : I→A.Val→ℕ)
    (F : ∀ i,Maps A natural (v i)) : Maps A natural (fun x => e.eval (fun i => v i x)) := by
  sorry

end HYM072.PolynomialMaps
