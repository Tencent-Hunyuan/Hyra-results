import Formal.FormulaFamily
import Formal.BoundedFamily
import Formal.PortDyadicWords

namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A : Format}

theorem of_nat_digits {w c : A.Val→ℕ} (W : Maps A natural w) (C : Maps A natural c) :
    Maps (A.pair natural) bit (fun z => (BitVec.ofNat (w z.1) (c z.1)).getLsbD z.2) := by
  sorry


theorem complement_digits {w : A.Val→ℕ} (W : Maps A natural w) (c : (x : A.Val)→BitVec (w x))
    (C : Maps (A.pair natural) bit (fun z => (c z.1).getLsbD z.2)) :
    Maps (A.pair natural) bit (fun z => (~~~(c z.1)).getLsbD z.2) := by
  sorry


theorem carry_uniform (bits : (A.pair natural).Val→Expr ℕ) (B : Generated (A.pair natural) bits)
    {w : A.Val→ℕ} (c : (x : A.Val)→BitVec (w x))
    (C : Maps (A.pair natural) bit (fun z => (c z.1).getLsbD z.2))
    {i : A.Val→ℕ} (I : Maps A natural i) (cap : Small A i) (cin : Bool) :
    Generated A (fun x => carryExpr (fun j => bits (x,j)) (c x) cin (i x)) := by
  sorry


theorem sum_bit_uniform (bits : (A.pair natural).Val→Expr ℕ) (B : Generated (A.pair natural) bits)
    {w : A.Val→ℕ} (c : (x : A.Val)→BitVec (w x))
    (C : Maps (A.pair natural) bit (fun z => (c z.1).getLsbD z.2))
    {i : A.Val→ℕ} (I : Maps A natural i) (cap : Small A i) :
    Generated A (fun x => addBit (fun j => bits (x,j)) (c x) (i x)) := by
  sorry


theorem less_constant_uniform (bits : (A.pair natural).Val→Expr ℕ) (B : Generated (A.pair natural) bits)
    {w c : A.Val→ℕ} (W : Maps A natural w) (small : Small A w) (C : Maps A natural c) :
    Generated A (fun x => lessConst (fun j => bits (x,j)) (w x) (c x)) := by
  sorry


theorem interval_uniform (bits : (A.pair natural).Val→Expr ℕ) (B : Generated (A.pair natural) bits)
    {w lo hi : A.Val→ℕ} (W : Maps A natural w) (small : Small A w) (L : Maps A natural lo) (H : Maps A natural hi) :
    Generated A (fun x => inInterval (fun j => bits (x,j)) (w x) (lo x) (hi x)) := by
  sorry


theorem word_compare_uniform (a b : (A.pair natural).Val→Expr ℕ) (F : Generated (A.pair natural) a) (G : Generated (A.pair natural) b)
    {w : A.Val→ℕ} (W : Maps A natural w) (small : Small A w) :
    Generated A (fun x => lessWord (fun j => a (x,j)) (fun j => b (x,j)) (w x)) := by
  sorry

end HYM072.PortableFormula
