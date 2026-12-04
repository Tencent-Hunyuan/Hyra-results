import Formal.ValidatedList

namespace HYM072
namespace CountedReader
open Encoding

theorem skip_consumption (one : Bits → Option Bits) (h : ∀ w r,one w=some r → r.length<w.length)
    (k : ℕ) (w r : Bits) (parsed : skip one k w=some r) : k+r.length≤w.length := by
  sorry


theorem validated_list_tail (f : Encoding.Field A) (ok : A → Bool)
    (consumes : ∀ w r,itemTail f ok w=some r → r.length<w.length) (w r : Bits) :
    listTail f ok w=some r ↔ ∃ xs,f.list.read w=some (xs,r) ∧ xs.all ok=true := by
  sorry

end CountedReader
end HYM072
