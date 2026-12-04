import Formal.ContainmentCertificate

namespace HYM072
open Matrix Polynomial Encoding

theorem effective_interaction_bound (H : Matrix (Fin 4) (Fin 4) ℝ)
    (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ) (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k) :
    0<matrixBound approx ∧ ∀ b, ∑ a, |H a b|≤matrixBound approx := by
  sorry


theorem graph_verifier_certificate (H : Matrix (Fin 4) (Fin 4) ℝ) (symm : ∀ a b,H a b=H b a)
    (off : ∀ a b,a≠b → H a b≤0) (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ)
    (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k)
    (Q : ℚ[X]) (hq : ∀ n : ℕ,0<n → 1≤Q.eval (n:ℚ)) (w : Bits) :
    let K := matrixBound approx
    let N := w.length
    let L := max 1 N
    let q := fun n : ℕ => Q.eval (n:ℚ)
    let v := rawVerifier approx q K w
    let p := lengthThresholds q K N
    v.Fits ((verifierResourcePoly Q K).eval N) ∧
    (1/2≤p.1 ∧ p.1<p.2 ∧ p.2≤1 ∧ 1/(2048*(K:ℚ)*L*q L)≤p.2-p.1) ∧
    ∀ z : GraphWire, graphField.decode w=some z → legalGraph z → 1/q N≤z.2.2.2.value-z.2.2.1.value →
      let E := wireGraphEnergy (interactionOf H) z
      (E≤z.2.2.1.value → ∃ x, ‖x‖=1 ∧ (p.2:ℝ)≤v.acceptance x) ∧
      ((z.2.2.2.value:ℝ)≤E → ∀ x, ‖x‖=1 → v.acceptance x≤(p.1:ℝ)) := by
  sorry

end HYM072
