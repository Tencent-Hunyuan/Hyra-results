module

public import HYM034.Foundation.Proofs.FourierNorm

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def sumFourierCoeff {ι : Type*} (a : ι → ℤ → ℂ) (k : ℤ) : ℂ := ∑' i, a i k

theorem summable_fourierWeight_family {ι : Type*} {s : ℝ} {a : ι → ℤ → ℂ}
    (ha : ∀ i, WeightedFourierSummable s (a i))
    (hn : Summable (fun i => fourierNorm s (a i))) :
    Summable (fun p : ι × ℤ => fourierWeight s (a p.1) p.2) := by
  exact (summable_prod_of_nonneg (fun _ => by unfold fourierWeight; positivity)).mpr ⟨ha, hn⟩

theorem sumFourierCoeff_weight_le {ι : Type*} {s : ℝ} {a : ι → ℤ → ℂ}
    (hs : 0 ≤ s) (ha : ∀ i, WeightedFourierSummable s (a i))
    (hn : Summable (fun i => fourierNorm s (a i))) (k : ℤ) :
    fourierWeight s (sumFourierCoeff a) k ≤ ∑' i, fourierWeight s (a i) k := by
  have hw := (summable_fourierWeight_family ha hn).prod_symm.prod_factor k
  have hnorm : Summable (fun i => ‖a i k‖) := hw.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun i => norm_le_fourierWeight hs (a i) k)
  unfold fourierWeight sumFourierCoeff
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hnorm) (Real.exp_pos _).le

/-- Absolutely summable families of analytic Fourier coefficients remain in
the same weighted space; this controls genuine infinite constructions. -/
theorem weightedFourierSummable_sum {ι : Type*} {s : ℝ} {a : ι → ℤ → ℂ}
    (hs : 0 ≤ s) (ha : ∀ i, WeightedFourierSummable s (a i))
    (hn : Summable (fun i => fourierNorm s (a i))) :
    WeightedFourierSummable s (sumFourierCoeff a) := by
  exact (summable_fourierWeight_family ha hn).prod_symm.prod.of_nonneg_of_le
    (fun _ => by unfold fourierWeight; positivity) (sumFourierCoeff_weight_le hs ha hn)

theorem fourierNorm_sum_le {ι : Type*} {s : ℝ} {a : ι → ℤ → ℂ}
    (hs : 0 ≤ s) (ha : ∀ i, WeightedFourierSummable s (a i))
    (hn : Summable (fun i => fourierNorm s (a i))) :
    fourierNorm s (sumFourierCoeff a) ≤ ∑' i, fourierNorm s (a i) := by
  have hw := summable_fourierWeight_family ha hn
  calc
    _ ≤ ∑' k : ℤ, ∑' i, fourierWeight s (a i) k :=
      (weightedFourierSummable_sum hs ha hn).tsum_le_tsum
        (sumFourierCoeff_weight_le hs ha hn) hw.prod_symm.prod
    _ = _ := hw.tsum_comm

theorem complexFourierSeries_sum {ι : Type*} {s : ℝ} {a : ι → ℤ → ℂ}
    (ha : ∀ i, WeightedFourierSummable s (a i))
    (hn : Summable (fun i => fourierNorm s (a i)))
    {z : ℂ} (hz : |2 * Real.pi * z.im| ≤ s) :
    complexFourierSeries (sumFourierCoeff a) z =
      ∑' i, complexFourierSeries (a i) z := by
  have hp : Summable (fun p : ι × ℤ => a p.1 p.2 * fourierCharacter p.2 z) := by
    apply (summable_fourierWeight_family ha hn).of_norm_bounded
    intro p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fourierCharacter_le p.2 hz) (norm_nonneg _)
  calc
    _ = ∑' k : ℤ, ∑' i, a i k * fourierCharacter k z := by
      simp only [complexFourierSeries, sumFourierCoeff, tsum_mul_right]
    _ = _ := hp.tsum_comm

end HYM034.Foundation.Construction
