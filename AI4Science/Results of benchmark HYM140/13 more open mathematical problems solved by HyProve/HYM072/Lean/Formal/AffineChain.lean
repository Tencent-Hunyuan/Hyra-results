import Formal.PromiseKarp
import Formal.OccurrenceCertificate

namespace HYM072
namespace PromiseKarp
open Polynomial

noncomputable def reciprocalPolynomial (P : ℕ → ℚ[X]) (i n : ℕ) : ℝ :=
  iteratedGapBound (fun j m => (↑((P j).eval (m:ℚ)) : ℝ)) i n

def composite (f : ℕ → Bits → Bits) (e : ℕ → Bits → AffineEstimate) : ℕ → Bits → AffineEstimate
  | 0,_ => AffineEstimate.identity
  | i+1,w => (composite f e i w).thenStep (e i (chain f i w))

/-- All hypotheses concern the simulator on words of valid syntax. -/
structure StageContract (k : ℕ) (valid : ℕ → Bits → Prop) (win : ℕ → Bits → EnergyWindow)
    (P : ℕ → ℚ[X]) (f : ℕ → Bits → Bits) (e : ℕ → Bits → AffineEstimate) : Prop where
  coefficients : ∀ i, i≤k → nonnegativeCoeffs (P i)
  positive : ∀ i, i≤k → ∀ w, valid i w → 0<(P i).eval (w.length:ℚ)
  output : ∀ i, i<k → ∀ w, valid i w → valid (i+1) (f i w)
  length : ∀ i, i<k → ∀ w, valid i w → w.length≤(f i w).length
  fits : ∀ i, i<k → ∀ w, valid i w → (e i w).Fits (win i w) (win (i+1) (f i w))
  error : ∀ i, i<k → ∀ w, valid i w → (e i w).error≤(e i w).scale*gap (win i w)/8
  scale : ∀ i, i<k → ∀ w, valid i w → 1/(↑((P (i+1)).eval ((f i w).length:ℚ)) : ℝ)≤(e i w).scale

end PromiseKarp
end HYM072
