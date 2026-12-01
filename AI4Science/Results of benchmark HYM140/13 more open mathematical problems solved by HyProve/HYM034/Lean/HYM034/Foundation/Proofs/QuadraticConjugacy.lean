module

public import HYM034.Foundation.Proofs.SymplecticNormalizer

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem complexMonomial_isBigO (a : ℂ) (m n : ℕ) :
    (fun z : ℂ => a * z ^ m * (star z) ^ n) =O[𝓝 0] (fun z => ‖z‖ ^ (m + n)) := by
  have hz : (fun z : ℂ => z) =O[𝓝 0] (fun z => ‖z‖) :=
    (isBigO_refl (fun z : ℂ => z) (𝓝 0)).norm_right
  have hs : (fun z : ℂ => star z) =O[𝓝 0] (fun z => ‖z‖) :=
    (Complex.conjCLE.isBigO_comp (fun z : ℂ => z) (𝓝 0)).norm_right
  convert ((hz.pow m).mul (hs.pow n)).const_mul_left a using 1
  · funext z; ring
  · funext z; exact pow_add ‖z‖ m n

theorem complexQuadratic_isBigO (a b c : ℂ) :
    (fun z : ℂ => a * z ^ 2 + b * z * star z + c * (star z) ^ 2)
      =O[𝓝 0] (fun z => ‖z‖ ^ 2) := by
  simpa only [pow_zero, pow_one, mul_one, zero_add, add_zero] using
    ((complexMonomial_isBigO a 2 0).add (complexMonomial_isBigO b 1 1)).add
      (complexMonomial_isBigO c 0 2)

theorem complexQuadratic_comp_error (a b c : ℂ) {g : ℂ → ℂ}
    (hg : g =O[𝓝 (0 : ℂ)] (fun z => ‖z‖))
    (hd : (fun z => g z - z) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 2)) :
    (fun z => (a * (g z) ^ 2 + b * g z * star (g z) + c * (star (g z)) ^ 2) -
      (a * z ^ 2 + b * z * star z + c * (star z) ^ 2))
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3) := by
  have hz : (fun z : ℂ => z) =O[𝓝 0] (fun z => ‖z‖) :=
    (isBigO_refl (fun z : ℂ => z) (𝓝 0)).norm_right
  have hs : (fun z : ℂ => star z) =O[𝓝 0] (fun z => ‖z‖) :=
    (Complex.conjCLE.isBigO_comp (fun z : ℂ => z) (𝓝 0)).norm_right
  have hgs : (fun z => star (g z)) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖) :=
    (Complex.conjCLE.isBigO_comp g (𝓝 0)).trans hg
  have hds : (fun z => star (g z) - star z) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 2) := by
    simpa only [map_sub, Complex.conjCLE_apply, starRingEnd_apply] using!
      (Complex.conjCLE.isBigO_comp (fun z => g z - z) (𝓝 0)).trans hd
  have hxx := quadratic_product_difference hg hz hd hd
  have hxy := quadratic_product_difference hg hs hd hds
  have hyy := quadratic_product_difference hgs hs hds hds
  convert ((hxx.const_mul_left a).add (hxy.const_mul_left b)).add
    (hyy.const_mul_left c) using 1
  funext z
  ring

theorem cubicPart_isBigO : cubicPart =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3) := by
  change (fun z => f30 * z ^ 3 + f21 * z ^ 2 * star z +
    f12 * z * (star z) ^ 2 + f03 * (star z) ^ 3) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3)
  simpa only [pow_zero, pow_one, mul_one, zero_add, add_zero] using!
    (((complexMonomial_isBigO f30 3 0).add (complexMonomial_isBigO f21 2 1)).add
      (complexMonomial_isBigO f12 1 2)).add (complexMonomial_isBigO f03 0 3)

theorem complexF_second_order :
    (fun z => complexF z - multiplier * z - quadraticPart z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3) := by
  have h₄₃ : (fun z : ℂ => ‖z‖ ^ 4) =O[𝓝 0] (fun z => ‖z‖ ^ 3) :=
    (isLittleO_norm_pow_norm_pow (by norm_num : 3 < 4)).isBigO
  have h := (complexF_normalizedPolynomial_error.trans h₄₃).add cubicPart_isBigO
  convert h using 1
  funext z
  simp only [normalizedPolynomial, quadraticPart, cubicPart]
  ring

/-- The homological equation is realized by the actual analytic symplectic
coordinate change, not only by formal polynomial substitution. -/
theorem normalizer_semiconjugacy_error :
    (fun z => complexF (normalizerComplex z) - normalizerComplex (multiplier * z))
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3) := by
  have hqh : quadraticNormalizer =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 2) :=
    complexQuadratic_isBigO h20 h11 h02
  have hφ := order_two_linear_bound normalizerComplex_second_order hqh
  have hdφ := order_two_error normalizerComplex_second_order hqh
  have hφ0 := hφ.trans_tendsto tendsto_norm_zero
  have hFφ := (complexF_second_order.comp_tendsto hφ0).trans (hφ.norm_left.pow 3)
  have hMφ := normalizerComplex_second_order.const_mul_left multiplier
  have hqφ := complexQuadratic_comp_error f20 f11 f02 hφ hdφ
  have hM : (fun z : ℂ => multiplier * z) =O[𝓝 0] (fun z => ‖z‖) :=
    ((isBigO_refl (fun z : ℂ => z) (𝓝 0)).norm_right).const_mul_left multiplier
  have hφM := (normalizerComplex_second_order.comp_tendsto
    (hM.trans_tendsto tendsto_norm_zero)).trans (hM.norm_left.pow 3)
  convert ((hFφ.add hMφ).add hqφ).sub hφM using 1
  funext z
  simp only [Function.comp_apply]
  have he := quadratic_homological_equation z
  change quadraticNormalizer (multiplier * z) - multiplier * quadraticNormalizer z =
    f20 * z ^ 2 + f11 * z * star z + f02 * (star z) ^ 2 at he
  unfold quadraticPart
  linear_combination -he

end HYM034.Foundation.Construction
