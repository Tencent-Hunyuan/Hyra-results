module

public import HYM092.Profile
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Fourier data on the half-cylinder. Index k denotes cos((2k+1)θ).
Each coefficient equation is an ordinary differential equation with two
angular neighbours. The first lower neighbour folds back onto index zero. -/

@[expose] public section
noncomputable section
open Set
namespace HYM092.Cylinder

def freq (k : ℕ) : ℝ := 2*(k : ℝ)+1
def diagTerm (t n q q₁ q₂ : ℝ) : ℝ :=
  q₂ + 2*q₁ + (1-n^2)*q - 4*(q₁+q)/t + 6*q/t^2
def downTerm (t n q q₁ : ℝ) : ℝ := 4*(q₁+q)/t - (8+2*n)*q/t^2
def upTerm (t n q q₁ : ℝ) : ℝ := 4*(q₁+q)/t + (2*n-8)*q/t^2

structure ModeFamily where
  threshold : ℝ
  one_lt : 1 < threshold
  q : ℕ → ℝ → ℝ
  q₁ : ℕ → ℝ → ℝ
  q₂ : ℕ → ℝ → ℝ
  cont₀ : ∀ k, ContinuousOn (q k) (Ioi threshold)
  cont₁ : ∀ k, ContinuousOn (q₁ k) (Ioi threshold)
  cont₂ : ∀ k, ContinuousOn (q₂ k) (Ioi threshold)
  deriv₀ : ∀ k t, threshold < t → HasDerivAt (q k) (q₁ k t) t
  deriv₁ : ∀ k t, threshold < t → HasDerivAt (q₁ k) (q₂ k t) t
  eqn₀ : ∀ t > threshold,
    diagTerm t 1 (q 0 t) (q₁ 0 t) (q₂ 0 t) +
    downTerm t 1 (q 0 t) (q₁ 0 t) + downTerm t 3 (q 1 t) (q₁ 1 t) = 0
  eqnSucc : ∀ k t, threshold < t →
    diagTerm t (freq (k+1)) (q (k+1) t) (q₁ (k+1) t) (q₂ (k+1) t) +
    upTerm t (freq k) (q k t) (q₁ k t) +
    downTerm t (freq (k+2)) (q (k+2) t) (q₁ (k+2) t) = 0
  lowBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t > threshold,
    t*(|q 0 t-1| + |q₁ 0 t|) ≤ C
  majorant : ℕ → ℝ
  majorant_nonneg : ∀ k, 0 ≤ majorant k
  summable : Summable majorant
  highBound : ∀ k t, threshold < t →
    t * (freq (k+1)^2 * |q (k+1) t| + freq (k+1) * |q₁ (k+1) t| +
      |q₂ (k+1) t|) ≤ majorant k

end HYM092.Cylinder
