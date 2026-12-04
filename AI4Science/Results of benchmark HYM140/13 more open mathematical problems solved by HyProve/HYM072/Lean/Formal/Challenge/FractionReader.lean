import Formal.FractionReader

namespace HYM072
namespace FractionReader
open StackProgram Encoding
open UIntReader (V payloadState)

theorem fraction_reader_linear (w : List Bool) (v : V) :
    ∃ z j,j≤16*w.length+22 ∧ Executes read ⟨v,tapes w [] [] [] []⟩ j z ∧
      match readFraction w with
      | none => z.state.valid=false
      | some (f,r) => z=⟨payloadState true none,tapes r [] [f.negative] (payload f.numerator).reverse (payload f.denominator).reverse⟩ := by
  sorry

end FractionReader
end HYM072
