import Formal.WorkFields

namespace HYM072
open Matrix WithLp
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {n m M : ℕ}

theorem lifted_work_bound (w : Fin m → Fin n) (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    ‖workLift (Config n) I (workTerms w)‖≤5/4*(m:ℝ) := by
  sorry


theorem work_field_errors (w : Fin m → Fin n) (u v : Fin M → Fin n) (ψ : Bool → Bool → Mediator)
    (L : ℝ) (hL : 100≤L) (unit : ∀ p r, ‖ψ p r‖=1) (near : ∀ p r, ‖ψ p r-basis00‖≤24/L) :
    let U := assemblyIsometry ψ u v
    let T := workLift (Config n) (ChainConfig M)
    ‖workCompression U (T (workTerms w))-workTerms w‖ ≤ 1152*m*M/L^2 ∧
      ‖workLeak U (T (workTerms w))‖ ≤ 48*m*M/L := by
  sorry

end HYM072
