import Formal.AffineChain

namespace HYM072
namespace PromiseKarp
open Polynomial Turing

theorem affine_chain_many_one (k : ℕ) (valid : ℕ → Bits → Prop) (win : ℕ → Bits → EnergyWindow)
    (P : ℕ → ℚ[X]) (D : ℕ → ℕ[X]) (f : ℕ → Bits → Bits) (e : ℕ → Bits → AffineEstimate)
    (contract : StageContract k valid win P f e)
    (sim : ∀ i, i<k → Simulator (valid i) (f i) (fun w => (D i).eval (w.length+⌈1/gap (win i w)⌉₊))) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,valid 0 w →
      1/(↑((P 0).eval (w.length:ℚ)) : ℝ)≤gap (win 0 w) →
      g w=chain f k w ∧ valid k (g w) ∧ 1/reciprocalPolynomial P k (g w).length≤gap (win k (g w)) ∧
      (composite f e k w).Fits (win 0 w) (win k (g w)) ∧
      ((win 0 w).energy≤(win 0 w).lower → (win k (g w)).energy≤(win k (g w)).lower) ∧
      ((win 0 w).upper≤(win 0 w).energy → (win k (g w)).upper≤(win k (g w)).energy) := by
  sorry

end PromiseKarp
end HYM072
