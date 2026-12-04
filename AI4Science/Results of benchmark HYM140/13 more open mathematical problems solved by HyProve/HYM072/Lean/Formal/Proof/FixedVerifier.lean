import Formal.FixedVerifier
import Formal.Proof.TIMGraph
import Formal.Proof.ContainmentCertificate
import Formal.Proof.AffineEncoding
import Mathlib.Tactic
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
  let H : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (hStar i j:ℝ)
  have sym (i j : Fin 4) : H i j=H j i := by fin_cases i <;> fin_cases j <;> norm_num [H,hStar]
  have off (i j : Fin 4) (h : i≠j) : H i j≤0 := by fin_cases i <;> fin_cases j <;> norm_num [H,hStar] at *
  have acc (k : ℕ) (i j : Fin 4) : |(hStar i j:ℝ)-H i j|≤1/(2:ℝ)^k := by simp [H]
  have eq : interactionOf H=fixedInteraction := by ext i j; simp [interactionOf,fixedInteraction,H,pairLabelsEquiv]
  have result := graph_verifier_certificate H sym off (fun _ => hStar) acc 1 (by simp) w
  dsimp only at result
  rw [show (fun n : ℕ => (1:ℚ[X]).eval (n:ℚ))=(fun _ => (1:ℚ)) by funext n; simp] at result
  refine ⟨result.1,?_,?_⟩
  · simpa only [unitGraphThresholds,eval_one,mul_one,Nat.cast_max,Nat.cast_one] using result.2.1
  · intro y read legal gap
    have trans := result.2.2 y read legal (by simpa using gap)
    rw [eq] at trans
    exact trans

theorem general_TIM_graph_verification {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (a b : ℚ) (ab : a<b) :
    let w := generalTIMToGraph J t g a b
    let E := matrixGround (timEven (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ))+timLongitudinal (fun i => (g i:ℝ)))
    (unitGraphVerifier w).distinguishes (unitGraphThresholds w.length) (E≤a) ((b:ℝ)≤E) := by
  obtain ⟨y,read,legal,gap,yes,no⟩ := general_TIM_to_unit_graph J t g a b ab
  obtain ⟨cy,cn⟩ := (fixed_graph_verifier _).2.2 y read legal gap
  exact ⟨fun h => cy (yes h),fun h => cn (no h)⟩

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
  let S := realMajorant P
  let Q := S.map (Nat.castRingHom ℚ)
  have eval (n : ℕ) : Q.eval (n:ℚ)=(↑(S.eval n):ℚ) := by simp [Q,eval_map,eval₂_at_apply]
  have positive (n : ℕ) : 1≤Q.eval (n:ℚ) := by
    rw [eval]; exact_mod_cast (real_polynomial_hardwire P n n le_rfl).1
  refine ⟨Q,fun i => by simp [Q,coeff_map],positive,?_⟩
  intro w
  obtain ⟨fits,th,decision⟩ := graph_verifier_certificate H symm off approx accurate Q (fun n _ => positive n) w
  refine ⟨fits,th,?_⟩
  intro z read legal pos gap
  have size := (graph_size_fields _ _ read).2.1
  have dom : P.eval (z.1:ℝ)≤(↑(Q.eval (w.length:ℚ)):ℝ) := by rw [eval]; exact_mod_cast (real_polynomial_hardwire P _ _ size).2
  have realgap := (one_div_le_one_div_of_le pos dom).trans gap
  have ratgap : 1/Q.eval (w.length:ℚ)≤z.2.2.2.value-z.2.2.1.value := by exact_mod_cast realgap
  exact decision z read legal ratgap
end HYM072
