module

public import HYM034.Foundation.Spec

@[expose] public section

noncomputable section
open Complex

namespace HYM034.Foundation.Construction

def multiplier : ℂ := (3 - (Real.sqrt 7 : ℂ) * I) / 4

theorem multiplier_add_conj : multiplier + star multiplier = (3 / 2 : ℂ) := by
  simp [multiplier]
  ring

/-- Nonresonance at every order; the proof uses integrality of roots of unity,
not a numerical approximation to the rotation angle. -/
theorem multiplier_pow_ne_one (n : ℕ) (hn : 0 < n) : multiplier ^ n ≠ 1 := by
  intro h
  have hi : IsIntegral ℤ multiplier := IsIntegral.of_pow hn (h ▸ isIntegral_one)
  have hc : (star multiplier) ^ n = 1 := by
    simpa only [star_pow, star_one] using congrArg (star : ℂ → ℂ) h
  have hj : IsIntegral ℤ (star multiplier) := IsIntegral.of_pow hn (hc ▸ isIntegral_one)
  have ht : IsIntegral ℤ (3 / 2 : ℂ) := multiplier_add_conj ▸ hi.add hj
  have hq : (3 / 2 : ℂ) ∈ Set.range (fun q : ℚ => (q : ℂ)) := ⟨3 / 2, by norm_num⟩
  obtain ⟨z, hz⟩ := ht.mem_range_ratCast_iff.mp hq
  have he : (2 : ℂ) * (z : ℂ) = 3 := by rw [hz]; norm_num
  have he' : 2 * z = (3 : ℤ) := by exact_mod_cast he
  omega

theorem multiplier_normSq : Complex.normSq multiplier = 1 := by
  have hs : Real.sqrt 7 ^ 2 = (7 : ℝ) := Real.sq_sqrt (by norm_num)
  simp [multiplier, Complex.normSq_apply]
  nlinarith

end HYM034.Foundation.Construction
