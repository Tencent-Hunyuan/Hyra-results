import Formal.GammaWriter

namespace HYM072
namespace BinaryWriter
open StackProgram WordWriter Polynomial

theorem pred_digits_clog (n : ℕ) : (n-1).bits.length = Nat.clog 2 n := by
  sorry


theorem ceil_power_growth (n : ℕ) : 2^Nat.clog 2 n ≤ 2*(n+1) := by
  sorry


theorem ceil_power_execution (n : ℕ) (out : List Bool) (v : Flag) :
    Within roundPower ⟨v,tapes (unary n) [] [] out⟩ (60*(n+1)^2+20)
      ⟨none,tapes [] [] [] (unary (2^Nat.clog 2 n)++out)⟩ := by
  sorry


theorem ceil_power_converter : Nonempty (Converter (fun n => unary (2^Nat.clog 2 n))) := by
  sorry

end BinaryWriter
end HYM072
