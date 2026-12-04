import Formal.FixedVerifier

namespace HYM072
open Encoding Polynomial Matrix

theorem fixed_graph_verifier (w : Bits) :
    let K := matrixBound (fun _ => hStar)
    let v := unitGraphVerifier w
    let p := unitGraphThresholds w.length
    v.Fits ((verifierResourcePoly 1 K).eval w.length) ∧
      (1/2≤p.1 ∧ p.1<p.2 ∧ p.2≤1 ∧ 1/(2048*(K:ℚ)*max 1 w.length)≤p.2-p.1) ∧
      ∀ y, graphField.decode w=some y → legalGraph y → 1≤y.2.2.2.value-y.2.2.1.value →
        v.distinguishes p (wireGraphEnergy fixedInteraction y≤y.2.2.1.value)
          ((y.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction y) := by
  sorry


theorem general_TIM_graph_verification {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (a b : ℚ) (ab : a<b) :
    let w := generalTIMToGraph J t g a b
    let E := matrixGround (timEven (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ))+timLongitudinal (fun i => (g i:ℝ)))
    (unitGraphVerifier w).distinguishes (unitGraphThresholds w.length) (E≤a) ((b:ℝ)≤E) := by
  sorry


theorem hidden_qubit_verifier (H : Matrix (Fin 4) (Fin 4) ℝ) (symm : ∀ a b,H a b=H b a)
    (off : ∀ a b,a≠b → H a b≤0) (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ)
    (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k) (P : ℝ[X]) :
    ∃ Q : ℚ[X], nonnegativeCoeffs Q ∧ (∀ N : ℕ,1≤Q.eval (N:ℚ)) ∧ ∀ w : Bits,
      let K := matrixBound approx
      let q := fun n : ℕ => Q.eval (n:ℚ)
      let p := lengthThresholds q K w.length
      let v := rawVerifier approx q K w
      v.Fits ((verifierResourcePoly Q K).eval w.length) ∧
      (1/2≤p.1 ∧ p.1<p.2 ∧ p.2≤1 ∧ 1/(2048*(K:ℚ)*max 1 w.length*q (max 1 w.length))≤p.2-p.1) ∧
      ∀ z, graphField.decode w=some z → legalGraph z → 0<P.eval (z.1:ℝ) →
        1/P.eval (z.1:ℝ)≤(↑(z.2.2.2.value-z.2.2.1.value):ℝ) →
          v.distinguishes p (wireGraphEnergy (interactionOf H) z≤z.2.2.1.value)
            ((z.2.2.2.value:ℝ)≤wireGraphEnergy (interactionOf H) z) := by
  sorry

end HYM072
