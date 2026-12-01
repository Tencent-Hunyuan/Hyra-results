module

public import HYM092.ModeData
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! Absolute Fourier bounds for the value and all partial derivatives through
order two. The low (resonant) mode is kept separate from the high-mode tail. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace HYM092.Cylinder
namespace ModeFamily

def series (f : ℕ → ℝ) : ℝ := f 0 + ∑' k : ℕ, f (k+1)

def term (P : ModeFamily) (k : ℕ) (t θ : ℝ) : Jet :=
  mode (freq k) (P.q k t) (P.q₁ k t) (P.q₂ k t) θ

def mixed (P : ModeFamily) (k : ℕ) (t θ : ℝ) : ℝ :=
  -freq k * P.q₁ k t * Real.sin (freq k * θ)

def fourierJet (P : ModeFamily) (t θ : ℝ) : Jet :=
  ⟨series (fun k => (P.term k t θ).val), series (fun k => (P.term k t θ).dt),
   series (fun k => (P.term k t θ).dtt), series (fun k => (P.term k t θ).da),
   series (fun k => (P.term k t θ).daa)⟩

theorem freq_ge_one (k : ℕ) : 1 ≤ freq k := by
  simp only [freq]
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem freq_nonneg (k : ℕ) : 0 ≤ freq k := le_trans zero_le_one (freq_ge_one k)

theorem tpos (P : ModeFamily) {t : ℝ} (ht : P.threshold < t) : 0 < t :=
  lt_trans zero_lt_one (P.one_lt.trans ht)

/-- Controlling the three weighted coefficients controls all unweighted first
and second derivatives, including the mixed derivative. -/
theorem coeff_bounds (P : ModeFamily) (k : ℕ) {t : ℝ} (ht : P.threshold < t) :
    |P.q (k+1) t| ≤ P.majorant k / t ∧
    freq (k+1) * |P.q (k+1) t| ≤ P.majorant k / t ∧
    freq (k+1)^2 * |P.q (k+1) t| ≤ P.majorant k / t ∧
    |P.q₁ (k+1) t| ≤ P.majorant k / t ∧
    freq (k+1) * |P.q₁ (k+1) t| ≤ P.majorant k / t ∧
    |P.q₂ (k+1) t| ≤ P.majorant k / t := by
  have htotal := (le_div_iff₀ (P.tpos ht)).2 (by
    simpa only [mul_comm t] using P.highBound k t ht)
  have hn := freq_ge_one (k+1)
  have hn' := freq_nonneg (k+1)
  have hsq : freq (k+1) ≤ freq (k+1)^2 := by nlinarith
  have h0 := abs_nonneg (P.q (k+1) t)
  have h1 := abs_nonneg (P.q₁ (k+1) t)
  have h2 := abs_nonneg (P.q₂ (k+1) t)
  have e0 : freq (k+1)^2 * |P.q (k+1) t| ≤ P.majorant k/t := by
    linarith [mul_nonneg hn' h1]
  have e1 : freq (k+1) * |P.q₁ (k+1) t| ≤ P.majorant k/t := by
    linarith [mul_nonneg (sq_nonneg (freq (k+1))) h0]
  have e2 : |P.q₂ (k+1) t| ≤ P.majorant k/t := by
    linarith [mul_nonneg (sq_nonneg (freq (k+1))) h0, mul_nonneg hn' h1]
  have hq : freq (k+1) * |P.q (k+1) t| ≤ P.majorant k/t :=
    (mul_le_mul_of_nonneg_right hsq h0).trans e0
  have u0 : |P.q (k+1) t| ≤ freq (k+1) * |P.q (k+1) t| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn h0
  have u1 : |P.q₁ (k+1) t| ≤ freq (k+1) * |P.q₁ (k+1) t| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn h1
  exact ⟨u0.trans hq, hq, e0, u1.trans e1, e1, e2⟩

private theorem abs_mul_cos (a x : ℝ) : |a * Real.cos x| ≤ |a| := by
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg a)

private theorem abs_mul_sin (a x : ℝ) : |a * Real.sin x| ≤ |a| := by
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (abs_nonneg a)

theorem term_bounds (P : ModeFamily) (k : ℕ) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    ‖(P.term (k+1) t θ).val‖ ≤ P.majorant k/t ∧
    ‖(P.term (k+1) t θ).dt‖ ≤ P.majorant k/t ∧
    ‖(P.term (k+1) t θ).dtt‖ ≤ P.majorant k/t ∧
    ‖(P.term (k+1) t θ).da‖ ≤ P.majorant k/t ∧
    ‖(P.term (k+1) t θ).daa‖ ≤ P.majorant k/t ∧
    ‖P.mixed (k+1) t θ‖ ≤ P.majorant k/t := by
  obtain ⟨h0,hn0,hnn0,h1,hn1,h2⟩ := P.coeff_bounds k ht
  simp only [Real.norm_eq_abs, term, mode, mixed]
  refine ⟨(abs_mul_cos ..).trans h0, (abs_mul_cos ..).trans h1, (abs_mul_cos ..).trans h2,
    (abs_mul_sin ..).trans ?_, (abs_mul_cos ..).trans ?_, (abs_mul_sin ..).trans ?_⟩
  · simpa only [abs_mul, abs_neg, abs_of_nonneg (freq_nonneg _)] using hn0
  · simpa only [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (freq (k+1)))] using hnn0
  · simpa only [abs_mul, abs_neg, abs_of_nonneg (freq_nonneg _)] using hn1

theorem majorant_div_le (P : ModeFamily) (k : ℕ) {t : ℝ} (ht : P.threshold < t) :
    P.majorant k/t ≤ P.majorant k :=
  div_le_self (P.majorant_nonneg k) (P.one_lt.trans ht).le

theorem series_eq_tsum {f : ℕ → ℝ} (h : Summable f) : series f = ∑' k, f k := by
  exact (h.tsum_eq_zero_add).symm

end ModeFamily
end HYM092.Cylinder
