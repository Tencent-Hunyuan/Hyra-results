import Formal.CanonicalRegister

namespace HYM072.RegisterAction
open BitArithmetic Encoding Polynomial

theorem canonical_nat_value (n : ℕ) : value (wordNat n)=n := by
  sorry


theorem canonical_nat_width (n : ℕ) : (wordNat n).length≤n+1 := by
  sorry


theorem store_uint_evaluation [DecidableEq R] (tmp dst : R) (ne : tmp≠dst) (e : WordExpr R) (s : Store R) :
    straightEval (storeUInt tmp dst ne e) s=
      some (Function.update (Function.update s tmp []) dst (wordNat (e.eval (fun i => value (s i))))) := by
  sorry


theorem polynomial_instructions [DecidableEq R] (ops : List (Instruction R)) {N : A → ℕ} {s t : A → Store R}
    (bound : BoundedStore N s) (eval : ∀ x,straightEval ops (s x)=some (t x)) :
    ∃ a : Action R,PolynomialRuns a N s t := by
  sorry

end HYM072.RegisterAction
