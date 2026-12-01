module

public import HYM034.Foundation.Proofs.PowerSeriesCircle
public import HYM034.Foundation.Proofs.RealFourierInverse
public import HYM034.Foundation.Proofs.AutomaticReducibility

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def linearCircleFirstCoeff (L : Plane →L[ℝ] Plane) (r : ℝ) (k : ℤ) : ℂ :=
  ((L (1,0)).1 : ℂ) * cosFourierCoeff r k +
    ((L (0,1)).1 : ℂ) * sinFourierCoeff r k

def linearCircleSecondCoeff (L : Plane →L[ℝ] Plane) (r : ℝ) (k : ℤ) : ℂ :=
  ((L (1,0)).2 : ℂ) * cosFourierCoeff r k +
    ((L (0,1)).2 : ℂ) * sinFourierCoeff r k

theorem weightedFourierSummable_linearCircle (L : Plane →L[ℝ] Plane) (s r : ℝ) :
    WeightedFourierSummable s (linearCircleFirstCoeff L r) ∧
      WeightedFourierSummable s (linearCircleSecondCoeff L r) :=
  ⟨weightedFourierSummable_add
    (weightedFourierSummable_const_mul (weightedFourierSummable_cos s r) _)
    (weightedFourierSummable_const_mul (weightedFourierSummable_sin s r) _),
   weightedFourierSummable_add
    (weightedFourierSummable_const_mul (weightedFourierSummable_cos s r) _)
    (weightedFourierSummable_const_mul (weightedFourierSummable_sin s r) _)⟩

theorem realFourierCoefficients_linearCircle (L : Plane →L[ℝ] Plane) (r : ℝ) :
    RealFourierCoefficients (linearCircleFirstCoeff L r) ∧
      RealFourierCoefficients (linearCircleSecondCoeff L r) :=
  ⟨realFourierCoefficients_add
    (realFourierCoefficients_const_mul (realFourierCoefficients_cos r) _)
    (realFourierCoefficients_const_mul (realFourierCoefficients_sin r) _),
   realFourierCoefficients_add
    (realFourierCoefficients_const_mul (realFourierCoefficients_cos r) _)
    (realFourierCoefficients_const_mul (realFourierCoefficients_sin r) _)⟩

theorem planeFourierSeries_linearCircle (L : Plane →L[ℝ] Plane) (r x : ℝ) :
    planeFourierSeries (linearCircleFirstCoeff L r) (linearCircleSecondCoeff L r) x =
      L (circlePoint r x) := by
  have hc := weightedFourierSummable_cos 0 r
  have hs := weightedFourierSummable_sin 0 r
  rw [planeLinearMap_apply L (circlePoint r x)]
  ext <;> change realFourierSeries (fun k => _ * cosFourierCoeff r k + _ * sinFourierCoeff r k) x = _
  all_goals rw [realFourierSeries_add (s := 0) (by norm_num)
    (weightedFourierSummable_const_mul hc _) (weightedFourierSummable_const_mul hs _),
    realFourierSeries_real_mul, realFourierSeries_real_mul, realFourierSeries_cos, realFourierSeries_sin]
  all_goals change _ = (r * Real.cos (2 * Real.pi * x)) * _ + (r * Real.sin (2 * Real.pi * x)) * _
  all_goals ring

theorem fourierNorm_linearCircle_le (L : Plane →L[ℝ] Plane) (s r : ℝ) :
    max (fourierNorm s (linearCircleFirstCoeff L r)) (fourierNorm s (linearCircleSecondCoeff L r)) ≤
      2 * ‖L‖ * Real.exp s * |r| := by
  have hb (v : Plane) (hv : ‖v‖ ≤ 1) : ‖L v‖ ≤ ‖L‖ := by
    exact (L.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg L))
  have h₁ := hb (1,0) (by norm_num [Prod.norm_def])
  have h₂ := hb (0,1) (by norm_num [Prod.norm_def])
  have h₁a : |(L (1,0)).1| ≤ ‖L‖ := (norm_fst_le _).trans h₁
  have h₁b : |(L (1,0)).2| ≤ ‖L‖ := (norm_snd_le _).trans h₁
  have h₂a : |(L (0,1)).1| ≤ ‖L‖ := (norm_fst_le _).trans h₂
  have h₂b : |(L (0,1)).2| ≤ ‖L‖ := (norm_snd_le _).trans h₂
  have bound (c d : ℝ) (hc : |c| ≤ ‖L‖) (hd : |d| ≤ ‖L‖) :
      fourierNorm s (fun k => (c : ℂ) * cosFourierCoeff r k + (d : ℂ) * sinFourierCoeff r k) ≤
        2 * ‖L‖ * Real.exp s * |r| := by
    calc
      _ ≤ fourierNorm s (fun k => (c : ℂ) * cosFourierCoeff r k) +
          fourierNorm s (fun k => (d : ℂ) * sinFourierCoeff r k) :=
        fourierNorm_add (weightedFourierSummable_const_mul (weightedFourierSummable_cos s r) _)
          (weightedFourierSummable_const_mul (weightedFourierSummable_sin s r) _)
      _ = |c| * fourierNorm s (cosFourierCoeff r) + |d| * fourierNorm s (sinFourierCoeff r) := by
        rw [fourierNorm_const_mul, fourierNorm_const_mul]; simp
      _ ≤ ‖L‖ * (|r| * Real.exp s) + ‖L‖ * (|r| * Real.exp s) := by
        exact add_le_add
          (mul_le_mul hc (fourierNorm_cos_le s r) (fourierNorm_nonneg _ _) (norm_nonneg L))
          (mul_le_mul hd (fourierNorm_sin_le s r) (fourierNorm_nonneg _ _) (norm_nonneg L))
      _ = _ := by ring
  exact max_le (bound _ _ h₁a h₂a) (bound _ _ h₁b h₂b)

end HYM034.Foundation.Construction
