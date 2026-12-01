module

public import HYM092.GreenDefs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! A cubic source is integrable on every positive tail. The remaining
lemma keeps track of mode weights when the two exponential kernels are
combined into a right inverse. -/

public section
open MeasureTheory Set
namespace HYM092.Cylinder

private theorem cubicComparison {T M : ℝ} {g : ℝ → ℝ} (hT : 0 < T)
    (hb : SourceBound T M g) {s : ℝ} (hs : T ≤ s) :
    |g s| ≤ M * s ^ (-3 : ℝ) := by
  have hpos : 0 < s := hT.trans_le hs
  rw [Real.rpow_neg hpos.le, Real.rpow_ofNat, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity : 0 < s^3)).2 (by simpa [mul_comm] using hb s hs)

theorem cubicSource_integrableOn {T M : ℝ} {g : ℝ → ℝ} (hT : 0 < T)
    (hg : ContinuousOn g (Ici T)) (hb : SourceBound T M g) :
    IntegrableOn g (Ioi T) := by
  have major := (integrableOn_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) hT).const_mul M
  apply major.mono' ((hg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
  exact cubicComparison hT hb (le_of_lt hs)

theorem cubicSource_tailBound {T M t : ℝ} {g : ℝ → ℝ} (hT : 0 < T)
    (hg : ContinuousOn g (Ici T)) (hb : SourceBound T M g) (ht : T ≤ t) :
    t^2 * |∫ s in Ioi t, g s| ≤ M/2 := by
  have htp : 0 < t := hT.trans_le ht
  have hi := (cubicSource_integrableOn hT hg hb).mono_set (Ioi_subset_Ioi ht)
  have hpow := integrableOn_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) htp
  have hcmp : ∀ᵐ s ∂(volume.restrict (Ioi t)), |g s| ≤ M * s^(-3 : ℝ) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact cubicComparison hT hb (ht.trans (le_of_lt hs))
  have hv : |∫ s in Ioi t, g s| ≤ M / (2*t^2) := calc
    _ ≤ ∫ s in Ioi t, |g s| := abs_integral_le_integral_abs
    _ ≤ ∫ s in Ioi t, M*s^(-3 : ℝ) := integral_mono_ae hi.abs (hpow.const_mul M) hcmp
    _ = M / (2*t^2) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) htp]
      norm_num
      field_simp
  have he := (le_div_iff₀ (by positivity : 0 < 2*t^2)).1 hv
  linarith

/-- The estimates are uniform in the angular frequency, including the
factor n² on the first derivative used in the perturbation argument. -/
theorem combineModeBounds {n M u A B : ℝ} (hn : 3 ≤ n) (hM : 0 ≤ M)
    (hu : |u| ≤ M) (hA : n * |A| ≤ 6*M) (hB : (n-1)*|B| ≤ M) :
    let q := -(A+B)/(2*n)
    let q₁ := ((n+1)*A-(n-1)*B)/(2*n)
    let q₂ := u-2*q₁+(n^2-1)*q
    n^2*|q| ≤ 256*n*M ∧ n^2*|q₁| ≤ 256*n*M ∧ |q₂| ≤ 256*n*M := by
  dsimp only
  let q := -(A+B)/(2*n)
  let q₁ := ((n+1)*A-(n-1)*B)/(2*n)
  change n^2 * |q| ≤ _ ∧ n^2*|q₁| ≤ _ ∧ |u-2*q₁+(n^2-1)*q| ≤ _
  have hn' : 0 < n := by linarith
  have hden : 0 < 2*n := by positivity
  have hBA : n*|B| ≤ 2*M := by
    nlinarith only [hB, mul_nonneg (show 0 ≤ n-2 by linarith) (abs_nonneg B)]
  have hqsmall : n^2*|q| ≤ 4*M := calc
    _ = (n/2)*|A+B| := by
      simp only [q, abs_div, abs_neg, abs_of_pos hden]
      field_simp
    _ ≤ (n/2)*(|A|+|B|) := mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)
    _ ≤ 4*M := by nlinarith only [hA,hBA]
  have hsmallA : (n+1)*|A| ≤ 12*M := by
    nlinarith only [hA, mul_nonneg (show 0 ≤ n-1 by linarith) (abs_nonneg A)]
  have hnum : |(n+1)*A-(n-1)*B| ≤ 13*M := calc
    _ ≤ |(n+1)*A| + |(n-1)*B| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le ((n+1)*A) (-((n-1)*B))
    _ = (n+1)*|A| + (n-1)*|B| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ n+1 by linarith),
        abs_of_nonneg (show 0 ≤ n-1 by linarith)]
    _ ≤ 13*M := by linarith
  have hq₁num : (2*n)*|q₁| ≤ 13*M := by
    simp only [q₁, abs_div, abs_of_pos hden]
    rw [mul_div_cancel₀ _ hden.ne']
    exact hnum
  have hq₁big := mul_le_mul_of_nonneg_left hq₁num hn'.le
  have hq₁small : |q₁| ≤ 13*M := by
    nlinarith only [hq₁num, mul_nonneg (show 0 ≤ 2*n-1 by linarith) (abs_nonneg q₁)]
  have hM' : M ≤ n*M := by
    nlinarith only [mul_nonneg (show 0 ≤ n-1 by linarith) hM]
  refine ⟨by linarith, by nlinarith only [hq₁big,hM',hM], ?_⟩
  calc
    _ ≤ |u-2*q₁| + |(n^2-1)*q| := abs_add_le ..
    _ ≤ (|u| + |2*q₁|) + |(n^2-1)*q| := by
      apply add_le_add_left
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le u (-(2*q₁))
    _ ≤ M + 2*(13*M) + 4*M := by
      have hnn : 0 ≤ n^2-1 := by nlinarith
      rw [abs_mul, abs_mul, abs_of_nonneg hnn]
      rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      nlinarith only [hu,hq₁small,hqsmall,abs_nonneg q]
    _ ≤ 256*n*M := by linarith

end HYM092.Cylinder
