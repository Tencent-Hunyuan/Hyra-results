module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import HYM034.FourierComposition

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory HYM034.Foundation.Construction
namespace HYM034.Fourier

def coeff (f : ℝ → ℝ) (k : ℤ) : ℂ :=
  ∫ x in (0:ℝ)..1, (f x : ℂ) * unitRotation (-(k:ℝ) * x)

theorem coeff_eq {s : ℝ} {f : ℝ → ℝ} {a : ℤ → ℂ} (hs : 0 ≤ s)
    (ha : WeightedFourierSummable s a) (har : RealFourierCoefficients a)
    (hf : ∀ x, realFourierSeries a x = f x) : coeff f = a := by
  funext k
  have he (x : ℝ) : (f x : ℂ) = fourierSeries a x := by
    rw [← hf, ← complexFourierSeries_real_value har, complexFourierSeries_real]
  simpa only [coeff,he] using integral_fourierSeries_coefficient hs ha k

theorem HasBound.canonical {s B : ℝ} {f : ℝ → ℝ} (hs : 0 ≤ s) (h : HasBound s f B) :
    WeightedFourierSummable s (coeff f) ∧ RealFourierCoefficients (coeff f) ∧
    (∀ t, realFourierSeries (coeff f) t = f t) ∧ fourierNorm s (coeff f) ≤ B := by
  obtain ⟨a,ha,har,hv,hn⟩ := h
  rw [coeff_eq hs ha har hv]
  exact ⟨ha,har,hv,hn⟩

theorem HasBound.weight_sum_le {s B : ℝ} {f : ℝ → ℝ} (hs : 0 ≤ s) (h : HasBound s f B)
    (S : Finset ℤ) : ∑ k ∈ S, fourierWeight s (coeff f) k ≤ B := by
  obtain ⟨ha,_,_,hn⟩ := h.canonical hs
  exact (ha.sum_le_tsum S (fun _ _ => by unfold fourierWeight; positivity)).trans hn

theorem coeff_average (f : ℝ → ℝ → ℝ) (hf : Continuous f.uncurry) (k : ℤ) :
    coeff (fun x => ∫ t in (0:ℝ)..1, f t x) k = ∫ t in (0:ℝ)..1, coeff (f t) k := by
  let g : ℝ → ℝ → ℂ := fun x t => (f t x : ℂ) * unitRotation (-(k:ℝ)*x)
  have hg : Continuous g.uncurry := by
    have hswap : Continuous (fun p : ℝ × ℝ => f p.2 p.1) := hf.comp continuous_swap
    change Continuous (fun p : ℝ × ℝ => (f p.2 p.1 : ℂ) * unitRotation (-(k:ℝ)*p.1))
    exact (Complex.continuous_ofReal.comp hswap).mul (by unfold unitRotation; fun_prop)
  have hi : IntegrableOn g.uncurry (uIoc (0:ℝ) 1 ×ˢ uIoc (0:ℝ) 1) :=
    (hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  calc
    _ = ∫ x in (0:ℝ)..1, ∫ t in (0:ℝ)..1, g x t := by
      unfold coeff
      apply intervalIntegral.integral_congr
      intro x _
      simp only [g,intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal]
    _ = _ := intervalIntegral_intervalIntegral_swap hi

/-- A uniformly bounded average has the same Fourier bound. For the applications
below the output is already analytic. Finite frequency sums then suffice to
control its norm, with no loss of strip width. -/
theorem average_bound {s B D : ℝ} {f : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hs : 0 ≤ s) (hf : Continuous f.uncurry)
    (hbound : ∀ t ∈ Icc (0:ℝ) 1, HasBound s (f t) B)
    (hv : HasBound s v D) (heq : ∀ x, v x = ∫ t in (0:ℝ)..1, f t x) :
    HasBound s v B := by
  obtain ⟨ha,hr,hev,_⟩ := hv.canonical hs
  refine ⟨_,ha,hr,hev,?_⟩
  apply Real.tsum_le_of_sum_le (fun k => by unfold fourierWeight; positivity)
  intro S
  have hc (k : ℤ) : Continuous (fun t => coeff (f t) k) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
    change Continuous (fun p : ℝ × ℝ => (f p.1 p.2 : ℂ) * unitRotation (-(k:ℝ)*p.2))
    exact (Complex.continuous_ofReal.comp hf).mul (by unfold unitRotation; fun_prop)
  have hw (k : ℤ) : Continuous (fun t => fourierWeight s (coeff (f t)) k) :=
    (hc k).norm.mul continuous_const
  have hk (k : ℤ) : fourierWeight s (coeff v) k ≤
      ∫ t in (0:ℝ)..1, fourierWeight s (coeff (f t)) k := by
    rw [show v = _ from funext heq]
    simp only [fourierWeight,coeff_average f hf k,intervalIntegral.integral_mul_const]
    apply mul_le_mul_of_nonneg_right (intervalIntegral.norm_integral_le_integral_norm (by norm_num)) (Real.exp_pos _).le
  calc
    _ ≤ ∑ k ∈ S, ∫ t in (0:ℝ)..1, fourierWeight s (coeff (f t)) k := Finset.sum_le_sum fun k _ => hk k
    _ = ∫ t in (0:ℝ)..1, ∑ k ∈ S, fourierWeight s (coeff (f t)) k := by
      rw [intervalIntegral.integral_finsetSum]
      exact fun k _ => (hw k).intervalIntegrable _ _
    _ ≤ ∫ _ in (0:ℝ)..1, B := intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_finsetSum _ fun k _ => hw k).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun t ht => (hbound t ht).weight_sum_le hs S)
    _ = B := by simp

end HYM034.Fourier
