import Formal.ProductPin

namespace HYM072
open Matrix WithLp

theorem pin_amplitude_normalized : (∑ b : Bool, pinAmplitude b * pinAmplitude b)=1 := by
  sorry


theorem pin_register_unit (m : ℕ) : ‖toLp 2 (pinState m)‖ = 1 := by
  sorry


theorem pin_local_expectation {m : ℕ} (u : Fin m) (A : Matrix Bool Bool ℂ) :
    expectPin m (atSite u A) =
      ∑ a : Bool, ∑ b : Bool, (pinAmplitude a:ℂ)*A a b*(pinAmplitude b:ℂ) := by
  sorry


theorem pin_cancel_expectation {m : ℕ} (i : Fin m) (W v : ℝ) (z : Bool) :
    expectPin m (atSite i (cancelField z W v)) = 0 := by
  sorry

end HYM072
