import Formal.FormulaFamily
import Formal.Proof.ExpressionMaps
import Formal.Proof.BoundedFamily
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortableFormula
open Polynomial Circuit PolynomialMaps
variable {A B : Format}
theorem fixed_expr (A : Format) (e : Expr ℕ) : Generated A (fun _ => e) := ⟨constant A expression e,small_const ..⟩
theorem constant_expr {v : A.Val→Bool} (V : Maps A bit v) : Generated A (fun x => .const (v x)) :=
  ⟨constant_map V,small_const _ 1⟩
theorem input_expr {v : A.Val→ℕ} (V : Maps A natural v) (bound : Small A v) : Generated A (fun x => .input (v x)) :=
  ⟨input_map V,small_add (small_const _ 1) bound⟩
theorem neg_expr {e : A.Val→Expr ℕ} (E : Generated A e) : Generated A (fun x => .neg (e x)) :=
  ⟨neg_map E.1,small_dom (small_add (small_const _ 1) E.2) (fun x => by simp [weight,inputBound,Expr.nodes]; omega)⟩
theorem bin_expr (op : BinOp) {e f : A.Val→Expr ℕ} (E : Generated A e) (F : Generated A f) :
    Generated A (fun x => .bin op (e x) (f x)) :=
  ⟨bin_map op E.1 F.1,small_dom (small_add (small_const _ 1) (small_add E.2 F.2))
    (fun x => by simp [weight,inputBound,Expr.nodes]; omega)⟩
theorem select_expr {p e f : A.Val→Expr ℕ} (P : Generated A p) (E : Generated A e) (F : Generated A f) :
    Generated A (fun x => selectExpr (p x) (e x) (f x)) :=
  bin_expr .disj (bin_expr .conj P E) (bin_expr .conj (neg_expr P) F)
theorem choose_expr {b : A.Val→Bool} {e f : A.Val→Expr ℕ} (D : Maps A bit b) (E : Generated A e) (F : Generated A f) :
    Generated A (fun x => if b x then e x else f x) := by
  refine ⟨choose D E.1 F.1,small_dom (small_add E.2 F.2) (fun x => ?_)⟩
  change weight (if b x then e x else f x)≤weight (e x)+weight (f x)
  split <;> omega
theorem compose_expr {p : A.Val→B.Val} {e : B.Val→Expr ℕ} (P : Maps A B p) (E : Generated B e) :
    Generated A (fun x => e (p x)) := ⟨compose P E.1,small_comp P E.2⟩

/-- A loop may extend a formula by a uniformly bounded number of nodes and wire
addresses in each round. The implementation writes the complete relocated gate list. -/
theorem formula_recursion (A : Format) (n : A.Val→ℕ) (N : Maps A natural n) (small : Small A n)
    (v : A.Val→ℕ→Expr ℕ) (base : Generated A (fun x => v x 0))
    (f : ((A.pair natural).pair expression).Val→Expr ℕ) (F : Maps ((A.pair natural).pair expression) expression f)
    (next : ∀ x i,i≤n x → f ((x,i),v x i)=v x (i+1))
    (g : (A.pair natural).Val→ℕ) (cost : Small (A.pair natural) g)
    (growth : ∀ x i,i<n x→weight (v x (i+1))≤weight (v x i)+g (x,i)) :
    Generated A (fun x => v x (n x)) := by
  obtain ⟨D,d⟩ := bounded_indices cost small
  obtain ⟨P,p⟩ := base.2
  obtain ⟨Q,q⟩ := small
  let U := P+Q*D
  have iter (x i) (h : i≤n x) : weight (v x i)≤P.eval (A.bits x).length+i*D.eval (A.bits x).length := by
    induction i with
    | zero => simpa using p x
    | succ i ih =>
      have last := growth x i (by omega)
      have c := d x i (by omega)
      have prev := ih (by omega)
      rw [Nat.add_one_mul i]; omega
  have cap (x i) (h : i≤n x) : weight (v x i)≤U.eval (A.bits x).length := by
    apply (iter x i h).trans
    simp only [U,eval_add,eval_mul]; gcongr; exact h.trans (q x)
  refine ⟨family_recursion A expression n N ⟨Q,q⟩ v base.1 f F next ?_,⟨U,fun x => cap x _ le_rfl⟩⟩
  refine ⟨16*(U+1)+3*U*(32*(2*U+3)+16),?_⟩
  intro x i h
  apply (expression_encoding_bound _).trans
  have b := cap x i h
  have one : (v x i).nodes≤U.eval (A.bits x).length := (Nat.le_add_right ..).trans b
  have both : inputBound (v x i)+(v x i).nodes≤U.eval (A.bits x).length := by simpa [weight,Nat.add_comm] using b
  simp only [eval_add,eval_mul,eval_one,eval_ofNat]; gcongr
end HYM072.PortableFormula
