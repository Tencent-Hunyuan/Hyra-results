import Formal.ExpressionMaps

namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {S : Format}

theorem formula_parts {e : S.Val→Expr ℕ} (E : Maps S expression e) :
    Maps S natural (fun x => (e x).nodes) ∧ Maps S (sequence gate) (fun x => portable (e x)) := by
  sorry


theorem from_parts {e : S.Val→Expr ℕ} (N : Maps S natural (fun x => (e x).nodes))
    (G : Maps S (sequence gate) (fun x => portable (e x))) : Maps S expression e := by
  sorry


theorem input_map {u : S.Val→ℕ} (U : Maps S natural u) : Maps S expression (fun x => .input (u x)) := by
  sorry


theorem constant_map {u : S.Val→Bool} (U : Maps S bit u) : Maps S expression (fun x => .const (u x)) := by
  sorry


theorem neg_map {e : S.Val→Expr ℕ} (E : Maps S expression e) : Maps S expression (fun x => .neg (e x)) := by
  sorry


theorem bin_map (op : BinOp) {e f : S.Val→Expr ℕ} (E : Maps S expression e) (F : Maps S expression f) :
    Maps S expression (fun x => .bin op (e x) (f x)) := by
  sorry


theorem select_map {p a b : S.Val→Expr ℕ} (P : Maps S expression p) (A : Maps S expression a) (B : Maps S expression b) :
    Maps S expression (fun x => selectExpr (p x) (a x) (b x)) := by
  sorry


theorem compile_map {e : S.Val→Expr ℕ} {s t : S.Val→ℕ} (E : Maps S expression e)
    (input : Maps S natural s) (scratch : Maps S natural t) :
    Maps S (sequence gate) (fun x => (e x).compile (fun i => s x+i) (t x)) := by
  sorry


theorem expression_encoding_bound (e : Expr ℕ) : (expression.bits e).length≤
    16*(e.nodes+1)+3*e.nodes*(32*(2*(inputBound e+e.nodes)+3)+16) := by
  sorry

end HYM072.PortableFormula
