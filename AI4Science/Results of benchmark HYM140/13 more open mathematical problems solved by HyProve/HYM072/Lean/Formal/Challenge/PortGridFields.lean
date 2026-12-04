import Formal.PortGridFields

namespace HYM072.PortGridScan
open BitArithmetic Encoding RegisterAction Polynomial
variable {X : Type}

theorem grid_test_value (axial : Bool) (den : WordExpr (Reg X)) (target : RatioExpr (Reg X)) (v : Reg X → ℕ)
    (dt : 0<target.den.eval v) :
    let j := v .index
    let d := den.eval v
    (gridTest axial den target).eval v=(decide (0<j ∧ |curve axial ((j:ℚ)/d)-target.eval v|≤errorAt axial d)).toNat := by
  sorry


theorem port_grid_algorithm [DecidableEq X] (axial : Bool) (den : WordExpr (Reg X)) (target : RatioExpr (Reg X)) :
    ∃ a : Action (Reg X),∃ P : Polynomial ℕ,∀ (b : X → Bits) (cnt : Bits) (r : ℚ) (d bound B : ℕ),
    value cnt=bound+1 → cnt.length≤B → bound+1≤B → (∀ i,(b i).length≤B) →
    (∀ i h,let v := fun k => value (state b [] i h k)
      den.eval v=d ∧ target.eval v=r ∧ 0<target.den.eval v) →
    Runs a (state b cnt 0 0) (state b [] (bound+1) ((gridSearch (curve axial) r (errorAt axial d) d bound).getD 0)) (P.eval B) := by
  sorry

end HYM072.PortGridScan
