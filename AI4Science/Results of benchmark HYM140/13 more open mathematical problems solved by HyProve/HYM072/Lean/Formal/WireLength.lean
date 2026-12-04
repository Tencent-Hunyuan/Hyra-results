import Formal.Wire
namespace HYM072.Encoding
def Field.Exact (a : Field α) := ∀ w x t, a.read w = some (x,t) → w = a.write x ++ t
end HYM072.Encoding
