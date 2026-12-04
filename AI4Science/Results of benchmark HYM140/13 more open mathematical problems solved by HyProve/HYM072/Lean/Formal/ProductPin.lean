import Formal.WeightedPinSystem
namespace HYM072
noncomputable def pinAmplitude (b : Bool) : ℝ := (if b then 2 else 1) / Real.sqrt 5
noncomputable def pinState (m : ℕ) (x : Config m) : ℝ := ∏ i, pinAmplitude (x i)
noncomputable def expectPin (m : ℕ) (A : QMatrix m) : ℂ :=
  ∑ x, ∑ y, (pinState m x : ℂ) * A x y * (pinState m y : ℂ)
end HYM072
