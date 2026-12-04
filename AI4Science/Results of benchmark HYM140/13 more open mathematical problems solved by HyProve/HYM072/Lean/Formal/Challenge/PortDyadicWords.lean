import Formal.PortDyadicWords

namespace HYM072.BitArithmetic
open RegisterAction Encoding Polynomial

theorem precision_payload_length (x : ℚ) : (payload (⌈x⌉₊-1)).length=tolerancePower x := by
  sorry


theorem dyadic_precision_register [DecidableEq R] (x : RatioExpr R) (field tmp dst : R)
    (ft : field≠tmp) (td : tmp≠dst) : ∃ a : Action R, ∃ P : Polynomial ℕ,∀ (s : Store R) (B : ℕ),
    let v := fun i => value (s i)
    0<x.den.eval v → (∀ i,(s i).length≤B) →
    Runs a s (Function.update (Function.update (Function.update s field []) tmp []) dst (tolerancePower (x.eval v)).bits) (P.eval B) := by
  sorry


theorem binary_power_register [DecidableEq R] (count dst : R) (ne : count≠dst) :
    ∃ a : Action R,∃ P : Polynomial ℕ,∀ (s : Store R) (B : ℕ), (∀ i,(s i).length≤B) → value (s count)≤B →
    Runs a s (Function.update (Function.update s count []) dst (List.replicate (value (s count)) false++[true])) (P.eval B) := by
  sorry


theorem binary_power_value (k : ℕ) : value (List.replicate k false++[true])=2^k := by
  sorry

end HYM072.BitArithmetic
