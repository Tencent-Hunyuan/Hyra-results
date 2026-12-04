import Formal.EdgeHistory

namespace HYM072
namespace EdgeHistory
open Encoding StackProgram BitArithmetic LabelReader Polynomial Turing

theorem history_detects_duplicates (es : List EdgeLabel) :
    let s := es.foldl update ([],[])
    (∀ e,VisitedTable.readAt (EdgeVisit.key e.1 e.2) s.1=decide (e∈es)) ∧
    (true∉s.2 ↔ es.Nodup) ∧ s.2.length=es.length := by
  sorry


theorem while_prefix [DecidableEq K] (k : K) (b : Bool) (n : ℕ) (tail : Bits) (base : K → Bits)
    (v : Ctl) (stop : tail.head?≠some b) :
    Within (whileBit k b) ⟨v,Function.update base k (List.replicate n b++tail)⟩ (2*n+2)
      ⟨arithmetic.put (packBit tail.head?),Function.update base k tail.tail⟩ := by
  sorry


theorem graph_duplicate_test (n : ℕ) (es : List EdgeLabel) (tail : Bits)
    (bound : ∀ e∈es,e.1<n ∧ e.2<n) :
    let w := unarySize n++edgeField.list.write es++tail
    ∃ z j,j≤cost.eval w.length ∧ Executes check ⟨arithmetic.put CountedReader.clean,mem w [] [] []⟩ j z ∧
      z.tapes output=[decide es.Nodup] := by
  sorry


theorem duplicate_test_machine :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ n (es : List EdgeLabel) tail,
      (∀ e∈es,e.1<n ∧ e.2<n) → g (unarySize n++edgeField.list.write es++tail)=[decide es.Nodup] := by
  sorry

end EdgeHistory
end HYM072
