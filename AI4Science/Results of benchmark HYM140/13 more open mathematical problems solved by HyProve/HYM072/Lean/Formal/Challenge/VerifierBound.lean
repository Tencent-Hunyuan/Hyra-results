import Formal.VerifierResources

namespace HYM072
open Circuit Encoding Polynomial

theorem verifier_polynomial_resources (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ) (Q : ℚ[X])
    (K : ℕ) (hk : 0<K) (hq : ∀ n : ℕ,0<n → 1≤Q.eval (n:ℚ)) (w : Bits) :
    (rawVerifier approx (fun n => Q.eval (n:ℚ)) K w).Fits ((verifierResourcePoly Q K).eval w.length) := by
  sorry

end HYM072
