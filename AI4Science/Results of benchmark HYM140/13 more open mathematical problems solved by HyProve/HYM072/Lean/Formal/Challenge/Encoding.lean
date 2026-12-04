import Formal.Encoding

namespace HYM072
namespace Encoding

theorem unpack_payload (n : ℕ) : unpack (payload n) = n := by
  sorry


theorem read_unary_code (n : ℕ) (w : Bits) : readUnary (unarySize n ++ w) = some (n,w) := by
  sorry


theorem read_uint_code (n : ℕ) (w : Bits) : readUInt (uint n ++ w) = some (n,w) := by
  sorry


theorem read_fraction_code (r : Fraction) (w : Bits) :
    readFraction (r.bits ++ w) = some (r,w) := by
  sorry


theorem unary_decode_exact (w : Bits) (n : ℕ) (t : Bits) (h : readUnary w = some (n,t)) :
    w = unarySize n ++ t := by
  sorry


theorem uint_decode_exact (w : Bits) (n : ℕ) (t : Bits) (h : readUInt w = some (n,t)) :
    w = uint n ++ t := by
  sorry

end Encoding
end HYM072
