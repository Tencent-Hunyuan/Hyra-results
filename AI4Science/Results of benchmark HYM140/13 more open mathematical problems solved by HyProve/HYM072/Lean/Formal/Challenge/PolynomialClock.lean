import Formal.PolynomialClock

namespace HYM072
namespace PolynomialClock
open Turing

theorem polynomial_clock_execution (C d N w : ℕ) :
    Path (code C d) (elapsed d N) ⟨some (start d),false,tape d N w⟩
      ⟨none,false,tape d N (w+C*(N+1)^d)⟩ := by
  sorry


theorem polynomial_clock_time (d N : ℕ) : elapsed d N≤(2*d+1)*(N+1)^d := by
  sorry

end PolynomialClock
end HYM072
