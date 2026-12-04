import Formal.Affine
import Formal.PromisePolynomial
namespace HYM072
open Polynomial

def iteratedGapBound (P : ℕ→ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0,n => 1+P 0 n
  | i+1,n => 2*(iteratedGapBound P i n)*(1+P (i+1) n)

/-- Integer-coefficient upper bounds for the inverse gap and total sequential running time. -/
noncomputable def gapMajorant (P : ℕ→Polynomial ℕ) : ℕ→Polynomial ℕ
  | 0 => 1+P 0
  | i+1 => 2*gapMajorant P i*(1+P (i+1))

noncomputable def sequentialTime (D P : ℕ→Polynomial ℕ) : ℕ→Polynomial ℕ
  | 0 => X
  | i+1 =>
    let C := sequentialTime D P i
    C+(D i).comp (C+(gapMajorant P i).comp C)
end HYM072
