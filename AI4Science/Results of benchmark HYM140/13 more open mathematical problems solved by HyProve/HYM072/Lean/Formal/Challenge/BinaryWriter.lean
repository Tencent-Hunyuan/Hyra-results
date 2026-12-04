import Formal.BinaryWriter

namespace HYM072
namespace BinaryWriter
open StackProgram Turing Encoding

theorem binary_increment_execution (d x o : List Bool) (v : V) :
    Steps incBinary ⟨v,tapes x d [] o⟩ (6*d.length+5) ⟨none,tapes x (incLE d) [] o⟩ := by
  sorry


theorem increment_binary_digits (n : ℕ) : incLE n.bits=(n+1).bits := by
  sorry


theorem digits_length (n : ℕ) : n.bits.length≤n := by
  sorry


theorem count_input_execution (w out : List Bool) (v : V) :
    Steps countInput ⟨v,tapes w [] [] out⟩ (w.length*(6*w.length+7)+2)
      ⟨none,tapes [] w.length.bits [] out⟩ := by
  sorry


theorem unary_header_reader (w o : Bits) (v : V) :
    ∃ (k : ℕ) (t : Bits) (s : Option Bool), k≤w.length ∧
      Steps countPrefix ⟨v,tapes w [] [] o⟩ (w.length*(6*w.length+7)+2) ⟨s,tapes t k.bits [] o⟩ ∧
      headerResult w k t s := by
  sorry


theorem normalized_payload (n : ℕ) : (if n.bits.isEmpty then [false] else n.bits).reverse=payload n := by
  sorry


theorem encode_counter_steps (n : ℕ) (out : Bits) (v : V) :
    Steps encodeCounter ⟨v,tapes [] n.bits [] out⟩ (7*(n.bits.length+1)+8)
      ⟨none,tapes [] [] [] (uint n++out)⟩ := by
  sorry


theorem unary_to_uint_steps (w out : List Bool) (v : V) :
    Steps encode ⟨v,tapes w [] [] out⟩ (20*(w.length+1)^2+8) ⟨none,tapes [] [] [] (uint w.length++out)⟩ := by
  sorry


theorem word_uint_serialization (w out : Bits) (v : V) :
    Steps encodeWord ⟨v,tapes w [] [] out⟩ (17*(w.length+1)+12)
      ⟨none,tapes [] [] [] (uint (BitArithmetic.value w)++out)⟩ := by
  sorry


theorem uint_writer_polynomial : Nonempty (TM2ComputableInPolyTime (fun x : List Bool => x) id (fun w => uint w.length)) := by
  sorry

end BinaryWriter
end HYM072
