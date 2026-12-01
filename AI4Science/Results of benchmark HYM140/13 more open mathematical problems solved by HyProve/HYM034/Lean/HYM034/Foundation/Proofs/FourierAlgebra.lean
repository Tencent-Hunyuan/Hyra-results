module

public import HYM034.Foundation.Proofs.ComplexFourier

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def fourierConvolution (a b : ℤ → ℂ) (n : ℤ) : ℂ := ∑' k : ℤ, a k * b (n - k)

def convolutionIndex : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem norm_le_fourierWeight {s : ℝ} (hs : 0 ≤ s) (a : ℤ → ℂ) (k : ℤ) :
    ‖a k‖ ≤ fourierWeight s a k := by
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))

theorem WeightedFourierSummable.norm {s : ℝ} {a : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hs : 0 ≤ s) : Summable (fun k => ‖a k‖) :=
  ha.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_le_fourierWeight hs a)

theorem convolution_weight_term_le {s : ℝ} (hs : 0 ≤ s) (a b : ℤ → ℂ) (n k : ℤ) :
    ‖a k * b (n - k)‖ * Real.exp (s * n.natAbs) ≤
      fourierWeight s a k * fourierWeight s b (n - k) := by
  have hab : (n.natAbs : ℝ) ≤ k.natAbs + (n - k).natAbs := by
    exact_mod_cast (show n.natAbs ≤ k.natAbs + (n - k).natAbs from
      by simpa using Int.natAbs_add_le k (n - k))
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hs)
  rw [mul_add, Real.exp_add] at he
  unfold fourierWeight
  rw [norm_mul]
  calc
    _ ≤ (‖a k‖ * ‖b (n - k)‖) *
        (Real.exp (s * k.natAbs) * Real.exp (s * (n - k).natAbs)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem weighted_convolution_majorant_summable {s : ℝ} {a b : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    Summable (fun p : ℤ × ℤ => fourierWeight s a p.2 * fourierWeight s b (p.1 - p.2)) := by
  have hp : Summable (fun p : ℤ × ℤ => fourierWeight s a p.1 * fourierWeight s b p.2) :=
    ha.mul_of_nonneg hb (fun k => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (fun k => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  simpa only [convolutionIndex, Function.comp_def] using!
    hp.comp_injective convolutionIndex.injective

theorem convolution_weight_norm_summable {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    Summable (fun p : ℤ × ℤ =>
      ‖a p.2 * b (p.1 - p.2)‖ * Real.exp (s * p.1.natAbs)) := by
  exact (weighted_convolution_majorant_summable ha hb).of_nonneg_of_le
    (fun p => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun p => convolution_weight_term_le hs a b p.1 p.2)

theorem convolution_weight_le {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (n : ℤ) :
    fourierWeight s (fourierConvolution a b) n ≤
      ∑' k : ℤ, ‖a k * b (n - k)‖ * Real.exp (s * n.natAbs) := by
  have hp : Summable (fun p : ℤ × ℤ => ‖a p.2 * b (p.1 - p.2)‖) :=
    ((ha.norm hs).mul_norm (hb.norm hs)).comp_injective convolutionIndex.injective
  have hn := hp.prod_factor n
  unfold fourierWeight fourierConvolution
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hn) (Real.exp_pos _).le

theorem weightedFourierSummable_convolution {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    WeightedFourierSummable s (fourierConvolution a b) := by
  exact (convolution_weight_norm_summable hs ha hb).prod.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (convolution_weight_le hs ha hb)

theorem fourierConvolution_weight_bound {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b) :
    (∑' n, fourierWeight s (fourierConvolution a b) n) ≤
      (∑' k, fourierWeight s a k) * ∑' k, fourierWeight s b k := by
  have hm := weighted_convolution_majorant_summable ha hb
  have hw := convolution_weight_norm_summable hs ha hb
  calc
    _ ≤ ∑' n : ℤ, ∑' k : ℤ, ‖a k * b (n - k)‖ * Real.exp (s * n.natAbs) :=
      (weightedFourierSummable_convolution hs ha hb).tsum_le_tsum
        (convolution_weight_le hs ha hb) hw.prod
    _ = ∑' p : ℤ × ℤ, ‖a p.2 * b (p.1 - p.2)‖ * Real.exp (s * p.1.natAbs) :=
      hw.tsum_prod.symm
    _ ≤ ∑' p : ℤ × ℤ, fourierWeight s a p.2 * fourierWeight s b (p.1 - p.2) :=
      hw.tsum_le_tsum (fun p => convolution_weight_term_le hs a b p.1 p.2) hm
    _ = ∑' p : ℤ × ℤ, fourierWeight s a p.1 * fourierWeight s b p.2 :=
      by simpa only [convolutionIndex] using!
        convolutionIndex.tsum_eq (fun p : ℤ × ℤ => fourierWeight s a p.1 * fourierWeight s b p.2)
    _ = _ := (ha.tsum_mul_tsum hb
      (ha.mul_of_nonneg hb (fun k => by exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        (fun k => by exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))).symm

end HYM034.Foundation.Construction
