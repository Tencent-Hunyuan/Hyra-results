import Formal.BankLayoutMaps

namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A : Format}

theorem mux_generated {m : A.Val→ℕ} (M : Maps A natural m) (cap : Small A m)
    {p a : (A.pair natural).Val→Expr ℕ} {b : A.Val→Expr ℕ}
    (P : Generated (A.pair natural) p) (F : Generated (A.pair natural) a) (B : Generated A b) :
    Generated A (fun x => (List.range (m x)).foldr (fun i acc => selectExpr (p (x,i)) (a (x,i)) acc) (b x)) := by
  sorry

end HYM072.PortableFormula
