import Formal.AffineFields

namespace HYM072
namespace BitArithmetic
open Encoding StackProgram

theorem fraction_expression_encoding (r : RatioExpr I) (x : I → Bits)
    (h : 0<r.den.eval (fun i => value (x i))) :
    let v := fun i => value (x i)
    r.layout.write x=(r.toFraction v h).bits ∧ (r.toFraction v h).value=r.eval v := by
  sorry


theorem affine_fields_values (f : AffinePort → Fraction) (u : Bool) :
    let x := fun p : AffinePort × FractionPart => value (fractionWords (f p.1) p.2)
    let t := f (if u then .upper else .lower)
    (0<(affineExpr u).den.eval x) ∧
    (affineExpr u).eval x=(f .offset).value+(f .scale).value*t.value+
      (if u then -(f .error).value else (f .error).value) := by
  sorry


theorem affine_threshold_field_writer :
    ∃ W : FieldWriter (AffinePort × FractionPart) affineLayout.write, ∀ (f : AffinePort → Fraction)
      (out : Bits) (L : ℕ) (h : ∀ p : AffinePort × FractionPart,(fractionWords (f p.1) p.2).length≤L),
    ∃ a b : Fraction,
      a.value=(f .offset).value+(f .scale).value*(f .lower).value+(f .error).value ∧
      b.value=(f .offset).value+(f .scale).value*(f .upper).value-(f .error).value ∧
      Within W.code ⟨packBit none,bank (fun p => fractionWords (f p.1) p.2) out⟩ (W.time.eval L)
        ⟨packBit none,bank (fun p => fractionWords (f p.1) p.2) (a.bits++b.bits++out)⟩ := by
  sorry

end BitArithmetic
end HYM072
