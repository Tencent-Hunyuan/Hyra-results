module

public import HYM034.Foundation.Proofs.FourierFiniteOperations
public import HYM034.Foundation.Proofs.BinaryHomogeneous

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Finset

namespace HYM034.Foundation.Construction

def binaryBasis {n : ℕ} (S : Finset (Fin n)) : Fin n → Plane :=
  S.piecewise (fun _ => (1, 0)) (fun _ => (0, 1))

def binaryDiagonalCoeff {n : ℕ} (p : Plane [×n]→L[ℝ] ℝ) (S : Finset (Fin n)) : ℝ :=
  p (binaryBasis S)

theorem binaryDiagonalCoeff_bound {n : ℕ} (p : Plane [×n]→L[ℝ] ℝ) (S : Finset (Fin n)) :
    |binaryDiagonalCoeff p S| ≤ ‖p‖ := by
  have he (i : Fin n) : ‖binaryBasis S i‖ = 1 := by
    by_cases hi : i ∈ S <;> simp [binaryBasis, Finset.piecewise, hi, Prod.norm_def]
  have h := p.le_opNorm (binaryBasis S)
  simpa only [binaryDiagonalCoeff, he, Finset.prod_const_one, mul_one, Real.norm_eq_abs] using h

theorem multilinear_diagonal_subsets {n : ℕ} (p : Plane [×n]→L[ℝ] ℝ) (z : Plane) :
    p (fun _ => z) = ∑ S : Finset (Fin n), binaryDiagonalCoeff p S * z.1 ^ S.card * z.2 ^ (n - S.card) := by
  have hz : (fun _ : Fin n => z) = (fun _ => z.1 • (1, 0)) + (fun _ => z.2 • (0, 1)) := by
    funext i; ext <;> simp
  rw [hz, p.map_add_univ]
  apply Finset.sum_congr rfl
  intro S _
  have he : S.piecewise (fun _ => z.1 • ((1, 0) : Plane)) (fun _ => z.2 • ((0, 1) : Plane)) =
      fun i => S.piecewise (fun _ => z.1) (fun _ => z.2) i • binaryBasis S i := by
    funext i
    by_cases hi : i ∈ S <;> simp [binaryBasis, Finset.piecewise, hi]
  rw [he, p.map_smul_univ, Finset.prod_piecewise]
  simp only [univ_inter, prod_const, card_sdiff, inter_univ, card_univ, Fintype.card_fin, smul_eq_mul]
  dsimp [binaryDiagonalCoeff]
  ring

def multilinearFourierCoeff {n : ℕ} (p : Plane [×n]→L[ℝ] ℝ) (a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ S : Finset (Fin n), (binaryDiagonalCoeff p S : ℂ) *
    fourierConvolution (fourierPower a S.card) (fourierPower b (n - S.card)) k

theorem multilinearFourier_properties {n : ℕ} {s R : ℝ}
    (p : Plane [×n]→L[ℝ] ℝ) {a b : ℤ → ℂ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (haR : fourierNorm s a ≤ R) (hbR : fourierNorm s b ≤ R) :
    WeightedFourierSummable s (multilinearFourierCoeff p a b) ∧
      RealFourierCoefficients (multilinearFourierCoeff p a b) ∧
      (∀ x, realFourierSeries (multilinearFourierCoeff p a b) x = p (fun _ => planeFourierSeries a b x)) ∧
      fourierNorm s (multilinearFourierCoeff p a b) ≤ ‖p‖ * (2 * R) ^ n := by
  let f (S : Finset (Fin n)) := fourierConvolution (fourierPower a S.card) (fourierPower b (n - S.card))
  have hf S : WeightedFourierSummable s (f S) := weightedFourierSummable_convolution hs
    (weightedFourierSummable_power hs ha _) (weightedFourierSummable_power hs hb _)
  have hfr S : RealFourierCoefficients (f S) := realFourierCoefficients_convolution hs
    (weightedFourierSummable_power hs ha _) (weightedFourierSummable_power hs hb _)
    (realFourierCoefficients_power hs ha har _) (realFourierCoefficients_power hs hb hbr _)
  have hterm S : WeightedFourierSummable s (fun k => (binaryDiagonalCoeff p S : ℂ) * f S k) :=
    weightedFourierSummable_const_mul (hf S) _
  refine ⟨weightedFourierSummable_finite_sum hs hterm,
    realFourierCoefficients_finite_sum (fun S => realFourierCoefficients_const_mul (hfr S) _), ?_, ?_⟩
  · intro x
    rw [multilinear_diagonal_subsets]
    change realFourierSeries (fun k => ∑ S : Finset (Fin n), (binaryDiagonalCoeff p S : ℂ) * f S k) x = _
    rw [realFourierSeries_finite_sum hs hterm]
    apply Finset.sum_congr rfl
    intro S _
    rw [realFourierSeries_real_mul]
    dsimp [f]
    rw [realFourierSeries_convolution hs (weightedFourierSummable_power hs ha _)
      (weightedFourierSummable_power hs hb _) (realFourierCoefficients_power hs ha har _)
      (realFourierCoefficients_power hs hb hbr _), realFourierSeries_power hs ha har,
      realFourierSeries_power hs hb hbr]
    dsimp [planeFourierSeries]
    ring
  · have hnorm S : fourierNorm s (f S) ≤ R ^ n := by
      have hcard : S.card ≤ n := by simpa using S.card_le_univ
      calc
        _ ≤ fourierNorm s (fourierPower a S.card) * fourierNorm s (fourierPower b (n - S.card)) :=
          fourierNorm_convolution hs (weightedFourierSummable_power hs ha _) (weightedFourierSummable_power hs hb _)
        _ ≤ R ^ S.card * R ^ (n - S.card) := by
          apply mul_le_mul
          · exact (fourierNorm_power_le hs ha _).trans (pow_le_pow_left₀ (fourierNorm_nonneg _ _) haR _)
          · exact (fourierNorm_power_le hs hb _).trans (pow_le_pow_left₀ (fourierNorm_nonneg _ _) hbR _)
          · exact fourierNorm_nonneg _ _
          · positivity
        _ = R ^ n := by rw [← pow_add, Nat.add_sub_of_le hcard]
    calc
      _ ≤ ∑ S : Finset (Fin n), fourierNorm s (fun k => (binaryDiagonalCoeff p S : ℂ) * f S k) :=
        fourierNorm_finite_sum hs hterm
      _ ≤ ∑ _S : Finset (Fin n), ‖p‖ * R ^ n := by
        apply Finset.sum_le_sum
        intro S _
        rw [fourierNorm_const_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (binaryDiagonalCoeff_bound p S) (hnorm S) (fourierNorm_nonneg _ _) (norm_nonneg _)
      _ = ‖p‖ * (2 * R) ^ n := by simp [Fintype.card_finset, mul_pow]; ring

end HYM034.Foundation.Construction
