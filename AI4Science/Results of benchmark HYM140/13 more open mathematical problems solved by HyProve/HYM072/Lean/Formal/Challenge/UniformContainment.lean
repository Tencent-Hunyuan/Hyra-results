import Formal.UniformContainment

namespace HYM072
open Turing Polynomial Encoding

theorem threshold_separation_polynomial (Q : ℚ[X]) (K N : ℕ) (hk : 0<K)
    (positive : ∀ n : ℕ,0<n→1≤Q.eval (n:ℚ)) :
    let D := (separationPolynomial Q K).eval N
    let q := fun n : ℕ => Q.eval (n:ℚ)
    let p := lengthThresholds q K N
    0<D ∧ 1/(D:ℚ)≤p.2-p.1 := by
  sorry


theorem containment_from_circuit_writer (H : Matrix (Fin 4) (Fin 4) ℝ)
    (symm : ∀ i j,H i j=H j i) (off : ∀ i j,i≠j→H i j≤0)
    (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ)
    (acc : ∀ k i j,|(approx k i j:ℝ)-H i j|≤1/(2:ℝ)^k)
    (Q : ℚ[X]) (coeff : nonnegativeCoeffs Q) (pos : ∀ n : ℕ,0<n→1≤Q.eval (n:ℚ))
    (v : Bits→VerifierCode) (gen : Nonempty (TM2ComputableInPolyTime id VerifierCode.bits v))
    (B : ℕ[X]) (fits : ∀ w,(v w).Fits (B.eval w.length))
    (peak : ∀ w,(v w).peak=(rawVerifier approx (fun n => Q.eval (n:ℚ)) (matrixBound approx) w).peak) :
    InStoqMA (sihProblem (interactionOf H) (fun n : ℕ => ((Q.eval (n:ℚ):ℚ):ℝ))) := by
  sorry

end HYM072
