import Formal.VerifierCode

namespace HYM072
open Circuit Encoding Matrix

theorem verifier_thresholds_all_lengths (Q : ℕ→ℚ) (K N : ℕ) (hk : 0<K) (hq : ∀ n, 0<n → 1≤Q n) :
    let p := lengthThresholds Q K N
    let L := max 1 N
    1/2≤p.1 ∧ p.1<p.2 ∧ p.2≤1 ∧ 1/(2048*(K:ℚ)*L*Q L)≤p.2-p.1 := by
  sorry


theorem raw_verifier_decision (H : Matrix (Fin 4) (Fin 4) ℝ) (symm : ∀ a b,H a b=H b a)
    (off : ∀ a b,a≠b → H a b≤0) (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ)
    (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k)
    (K : ℕ) (hk : 0<K) (bound : ∀ b, ∑ a,|H a b|≤K) (Q : ℕ→ℚ) (hq : ∀ n, 0<n → 1≤Q n)
    (w : Bits) (z : GraphWire) (read : graphField.decode w=some z) (legal : legalGraph z)
    (gap : 1/Q w.length≤z.2.2.2.value-z.2.2.1.value) :
    let p := lengthThresholds Q K w.length
    let E := wireGraphEnergy (interactionOf H) z
    let v := rawVerifier approx Q K w
    (E≤z.2.2.1.value → (p.2:ℝ)≤v.peak) ∧ (z.2.2.2.value≤E → v.peak≤(p.1:ℝ)) := by
  sorry

end HYM072
