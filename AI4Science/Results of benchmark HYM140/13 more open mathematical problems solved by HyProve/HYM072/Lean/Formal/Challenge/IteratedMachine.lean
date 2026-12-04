import Formal.IteratedMachine

namespace HYM072.IteratedMachine
open Turing Polynomial
open MachineCleanup (Run)
variable (t : FinTM2) (a : t.Γ t.k₀ ≃ Bool) (b : t.Γ t.k₁ ≃ Bool)

theorem bounded_iteration {Z A : Type} (enc : A→Bits) (f : A→A)
    (F : TM2ComputableInPolyTime enc enc f) (k : Z→ℕ) (s : Z→ℕ→A)
    (next : ∀ z i,i≤k z → f (s z i)=s z (i+1))
    (P : ℕ[X]) (width : ∀ z i,i≤k z →
      (enc (s z i)).length≤P.eval (unarySize (k z)++enc (s z 0)).length) :
    Nonempty (TM2ComputableInPolyTime (fun z => unarySize (k z)++enc (s z 0))
      enc (fun z => s z (k z+1))) := by
  sorry

end HYM072.IteratedMachine
