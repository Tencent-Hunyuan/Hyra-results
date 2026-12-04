import Formal.BankAssignments

namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan Polynomial
variable {I J D : Type}

theorem reindexed_word (f : I → J) (e : WordExpr I) (x : J → ℕ) :
    (reindexWord f e).eval x=e.eval (fun i => x (f i)) := by
  sorry


theorem unassigned_bank (source : I → Public) (dest : D → Public) (terms : D → WordExpr I) (b : Bank)
    (ds : List D) (j : Public) (h : ∀ d∈ds,j≠dest d) : bankBatch source dest terms b ds j=b j := by
  sorry


theorem assigned_bank (source : I → Public) (dest : D → Public) (inj : Function.Injective dest)
    (terms : D → WordExpr I) (b : Bank) (ds : List D) (d : D) (h : d∈ds) :
    bankBatch source dest terms b ds (dest d)=wordNat ((terms d).eval (fun i => value (b (source i)))) := by
  sorry


theorem word_batch_program (source : I → Public) (dest : D → Public) (terms : D → WordExpr I)
    (disjoint : ∀ i d,source i≠dest d) (ds : List D) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (B : ℕ),
    (∀ i,(start b i).length≤B) → Runs a (start b) (start (bankBatch source dest terms b ds)) (P.eval B) := by
  sorry

end HYM072.AssemblyInput
