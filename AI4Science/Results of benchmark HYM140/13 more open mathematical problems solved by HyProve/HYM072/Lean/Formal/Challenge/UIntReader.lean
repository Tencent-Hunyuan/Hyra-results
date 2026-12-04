import Formal.UIntReader

namespace HYM072
namespace UIntReader
open StackProgram Encoding

theorem uint_reader_execution (k : ℕ) (t out : List Bool) (marked : Bool) (empty : marked=false → t=[]) (v : V) :
    let w := List.replicate k true++(if marked then false::t else [])
    Executes read ⟨v,tapes w [] out⟩ (8*k+6)
      ⟨payloadState (marked && wellFormed k t) none,tapes (t.drop k) [] ((paddedTake k t).reverse++out)⟩ := by
  sorry


theorem read_uint_in_linear_steps (w out : List Bool) (v : V) :
    ∃ (valid : Bool) (digits rest : List Bool) (steps : ℕ), steps≤8*w.length+6 ∧
      Executes read ⟨v,tapes w [] out⟩ steps ⟨payloadState valid none,tapes rest [] (digits++out)⟩ ∧
      (if valid then some (unpack digits.reverse,rest) else none)=readUInt w := by
  sorry


theorem read_valid_uint (w out rest : List Bool) (v : V) (n : ℕ) (h : readUInt w=some (n,rest)) :
    Within read ⟨v,tapes w [] out⟩ (8*w.length+6)
      ⟨payloadState true none,tapes rest [] ((payload n).reverse++out)⟩ := by
  sorry

end UIntReader
end HYM072
