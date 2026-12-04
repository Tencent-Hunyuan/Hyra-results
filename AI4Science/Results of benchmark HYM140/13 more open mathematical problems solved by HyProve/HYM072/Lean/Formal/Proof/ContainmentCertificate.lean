import Formal.ContainmentCertificate
import Formal.Proof.QuantumMeasurement
import Formal.Proof.VerifierBound
import Mathlib.Tactic
namespace HYM072
open Matrix Polynomial Encoding

theorem effective_interaction_bound (H : Matrix (Fin 4) (Fin 4) ℝ)
    (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ) (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k) :
    0<matrixBound approx ∧ ∀ b, ∑ a, |H a b|≤matrixBound approx := by
  let C (a b : Fin 4) := ⌈|approx 3 a b|⌉₊
  refine ⟨by unfold matrixBound; omega,?_⟩
  intro b
  have each (a : Fin 4) : |H a b|≤(C a b:ℝ)+1 := by
    have ceil : |(approx 3 a b:ℝ)|≤(C a b:ℝ) := by exact_mod_cast (Nat.le_ceil |approx 3 a b|)
    have err := accurate 3 a b
    have tri := abs_sub_abs_le_abs_sub (H a b) (approx 3 a b:ℝ)
    rw [abs_sub_comm] at err
    norm_num at err; linarith
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => each a)
  have total : ∑ a,C a b≤∑ j,∑ a,C a j := Finset.single_le_sum (f:=fun j : Fin 4 => ∑ a,C a j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at sum
  change _≤((4+∑ j,∑ a,C a j:ℕ):ℝ)
  push_cast
  have lift := (Nat.cast_le (α:=ℝ)).mpr total
  push_cast at lift
  linarith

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
  let K := matrixBound approx
  let q := fun n : ℕ => Q.eval (n:ℚ)
  let v := rawVerifier approx q K w
  obtain ⟨hk,col⟩ := effective_interaction_bound H approx accurate
  refine ⟨verifier_polynomial_resources approx Q K hk hq w,verifier_thresholds_all_lengths q K _ hk hq,?_⟩
  intro z read legal gap
  obtain ⟨yes,no⟩ := raw_verifier_decision H symm off approx accurate K hk col q hq w z read legal gap
  obtain ⟨upper,x,unit,winner⟩ := verifier_peak_attained v.action
  refine ⟨fun h => ⟨x,unit,(yes h).trans_eq winner.symm⟩,fun h y norm => (upper y ?_).trans (no h)⟩
  intro zero; simp [zero] at norm
end HYM072
