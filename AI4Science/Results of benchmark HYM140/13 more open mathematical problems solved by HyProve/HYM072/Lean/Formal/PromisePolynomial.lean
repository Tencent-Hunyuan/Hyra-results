import Formal.Promises
import Mathlib.LinearAlgebra.Lagrange
namespace HYM072
open Polynomial
/-- Bounds for input-length polynomials can be taken to have natural coefficients. -/
noncomputable def naturalMajorant (p : Polynomial ℚ) : Polynomial ℕ :=
  p.sum fun i c => monomial i ⌈|c|⌉₊
end HYM072
