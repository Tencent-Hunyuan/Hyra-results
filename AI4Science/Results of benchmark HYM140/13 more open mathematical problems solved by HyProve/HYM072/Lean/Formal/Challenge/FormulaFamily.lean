import Formal.FormulaFamily

namespace HYM072.PortableFormula
open Polynomial Circuit PolynomialMaps
variable {A B : Format}

theorem fixed_expr (A : Format) (e : Expr ℕ) : Generated A (fun _ => e) := by
  sorry


theorem constant_expr {v : A.Val→Bool} (V : Maps A bit v) : Generated A (fun x => .const (v x)) := by
  sorry


theorem input_expr {v : A.Val→ℕ} (V : Maps A natural v) (bound : Small A v) : Generated A (fun x => .input (v x)) := by
  sorry


theorem neg_expr {e : A.Val→Expr ℕ} (E : Generated A e) : Generated A (fun x => .neg (e x)) := by
  sorry


theorem bin_expr (op : BinOp) {e f : A.Val→Expr ℕ} (E : Generated A e) (F : Generated A f) :
    Generated A (fun x => .bin op (e x) (f x)) := by
  sorry


theorem select_expr {p e f : A.Val→Expr ℕ} (P : Generated A p) (E : Generated A e) (F : Generated A f) :
    Generated A (fun x => selectExpr (p x) (e x) (f x)) := by
  sorry


theorem choose_expr {b : A.Val→Bool} {e f : A.Val→Expr ℕ} (D : Maps A bit b) (E : Generated A e) (F : Generated A f) :
    Generated A (fun x => if b x then e x else f x) := by
  sorry


theorem compose_expr {p : A.Val→B.Val} {e : B.Val→Expr ℕ} (P : Maps A B p) (E : Generated B e) :
    Generated A (fun x => e (p x)) := by
  sorry


theorem formula_recursion (A : Format) (n : A.Val→ℕ) (N : Maps A natural n) (small : Small A n)
    (v : A.Val→ℕ→Expr ℕ) (base : Generated A (fun x => v x 0))
    (f : ((A.pair natural).pair expression).Val→Expr ℕ) (F : Maps ((A.pair natural).pair expression) expression f)
    (next : ∀ x i,i≤n x → f ((x,i),v x i)=v x (i+1))
    (g : (A.pair natural).Val→ℕ) (cost : Small (A.pair natural) g)
    (growth : ∀ x i,i<n x→weight (v x (i+1))≤weight (v x i)+g (x,i)) :
    Generated A (fun x => v x (n x)) := by
  sorry

end HYM072.PortableFormula
