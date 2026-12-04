import Formal.PortGridScan

namespace HYM072.PortGridScan
open BitArithmetic Encoding RegisterAction Polynomial
variable {X : Type} [DecidableEq X]

theorem select_word_value (c x y : WordExpr R) (v : R → ℕ) (b : Bool) (bit : c.eval v=b.toNat) :
    (selectWord c x y).eval v=if b then x.eval v else y.eval v := by
  sorry


theorem grid_scan_program (e : WordExpr (Reg X)) : ∃ a : Action (Reg X),∃ P : Polynomial ℕ,
    ∀ (b : X → Bits) (cnt : Bits) (test : ℕ → Bool) (B : ℕ),
    test 0=false → cnt.length≤B → value cnt≤B → (∀ x,(b x).length≤B) →
    (∀ j,j<value cnt → e.eval (fun k => value (state b [] j (firstMatch test j) k))=(test j).toNat) →
    Runs a (state b cnt 0 0) (state b [] (value cnt) (firstMatch test (value cnt))) (P.eval B) := by
  sorry

end HYM072.PortGridScan
