import Formal.ActionCost

namespace HYM072
namespace RegisterAction
open StackProgram BitArithmetic Polynomial
variable {R : Type} [DecidableEq R]

theorem execution_stack_length [DecidableEq K] {p : Program K V} {s t : Memory K V} {i : ℕ}
    (r : Executes p s i t) (k : K) : (t.tapes k).length≤(s.tapes k).length+i := by
  sorry


theorem bounded_after_run {a : Action R} {size : A → ℕ} {s t : A → Store R}
    (h : PolynomialRuns a size s t) (budget : BoundedStore size s) : BoundedStore size t := by
  sorry


theorem polynomial_sequence {a b : Action R} {size : A → ℕ} {s t u : A → Store R}
    (p : PolynomialRuns a size s t) (q : PolynomialRuns b size t u) : PolynomialRuns (a.seq b) size s u := by
  sorry


theorem polynomial_expression (d : R) (e : WordExpr R) {size : A → ℕ} {s : A → Store R}
    (h : BoundedStore size s) :
    PolynomialRuns (Action.setExpr d e) size s (fun u => Function.update (s u) d (e.digits (s u))) := by
  sorry


theorem polynomial_format {f : Store R → Bits} (d : R) (F : FieldWriter R f) {size : A → ℕ} {s : A → Store R} (h : BoundedStore size s) :
    PolynomialRuns (Action.format d F) size s (fun u => Function.update (s u) d (f (s u))) := by
  sorry


theorem polynomial_pour (src : R) (ds : List R) (nd : ds.Nodup) (ne : src∉ds) {size : A → ℕ} {s : A → Store R}
    (h : BoundedStore size s) :
    PolynomialRuns (Action.pour src ds) size s (fun u => Function.update (prefixed ds (s u src).reverse (s u)) src []) := by
  sorry


theorem polynomial_counted (c : R) (a : Action R) {size : A → ℕ} (s : A → Store R) (t : A → ℕ → Store R)
    (start : ∀ u,Function.update (s u) c []=t u 0) (bound : BoundedStore size s)
    (counts : ∃ P : Polynomial ℕ,∀ u,value (s u c)≤P.eval (size u))
    (body : ∃ Q : Polynomial ℕ,∀ u j,j<value (s u c) → Runs a (t u j) (t u (j+1)) (Q.eval (size u))) :
    PolynomialRuns (a.counted c) size s (fun u => t u (value (s u c))) := by
  sorry

end RegisterAction
end HYM072
