import Formal.PromiseKarp

namespace HYM072
namespace PromiseKarp
open Turing Polynomial

theorem polynomial_clock_bound (p : Polynomial ℕ) : ∃ C d : ℕ, ∀ n : ℕ, p.eval n≤C*(n+1)^d := by
  sorry


theorem cutoff_on_promised_words (P : Bits → Prop) (f : Bits → Bits) (time : Bits → ℕ)
    (sim : Simulator P f time) (D : Polynomial ℕ) (bound : ∀ w, P w → time w≤D.eval w.length) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,P w → g w=f w := by
  sorry


theorem fixed_chain_cutoff (valid : ℕ → Bits → Prop) (f : ℕ → Bits → Bits)
    (time : ℕ → Bits → ℕ) (D : ℕ → Polynomial ℕ)
    (k : ℕ) (sim : ∀ i, i<k → Simulator (valid i) (f i) (time i))
    (bound : ∀ i, i<k → ∀ w, valid i w → time i w≤(D i).eval w.length)
    (next : ∀ i, i<k → ∀ w, valid i w → valid (i+1) (f i w)) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧
      ∀ w, valid 0 w → valid k (g w) ∧ g w=chain f k w := by
  sorry

end PromiseKarp
end HYM072
