module

public import HYM034.Foundation.Proofs.ElementaryCanonical
public import HYM034.Foundation.Proofs.SecondOrderComposition

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Hamiltonian vector field of `a*x^3 + b*x^2*y + c*x*y^2 + d*y^3`. -/
def cubicHamiltonianField (a b c d : ℝ) (z : Plane) : Plane :=
  (quadraticForm2 b (2 * c) (3 * d) z, quadraticForm2 (-3 * a) (-2 * b) (-c) z)

theorem cubicHamiltonianField_isBigO (a b c d : ℝ) :
    cubicHamiltonianField a b c d =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2) :=
  (quadraticForm2_isBigO b (2 * c) (3 * d)).prod_left
    (quadraticForm2_isBigO (-3 * a) (-2 * b) (-c))

theorem cubicHamiltonianField_comp_error (a b c d : ℝ) {g : Plane → Plane}
    (hg : g =O[𝓝 (0 : Plane)] (fun z => ‖z‖))
    (hd : (fun z => g z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) :
    (fun z => cubicHamiltonianField a b c d (g z) - cubicHamiltonianField a b c d z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3) :=
  (quadraticForm2_comp_error b (2 * c) (3 * d) hg hd).prod_left
    (quadraticForm2_comp_error (-3 * a) (-2 * b) (-c) hg hd)

theorem cubicXFlow_jet (a : ℝ) :
    (fun z => cubicXFlow a z - z - cubicHamiltonianField a 0 0 0 z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3) := by
  convert (isBigO_zero (fun z : Plane => ‖z‖ ^ 3) (𝓝 0) :
    (fun _ : Plane => (0 : Plane)) =O[𝓝 (0 : Plane)] _) using 1
  funext z
  apply Prod.ext <;> simp [cubicXFlow, cubicHamiltonianField, quadraticForm2]

theorem cubicYFlow_jet (d : ℝ) :
    (fun z => cubicYFlow d z - z - cubicHamiltonianField 0 0 0 d z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3) := by
  convert (isBigO_zero (fun z : Plane => ‖z‖ ^ 3) (𝓝 0) :
    (fun _ : Plane => (0 : Plane)) =O[𝓝 (0 : Plane)] _) using 1
  funext z
  apply Prod.ext <;> simp [cubicYFlow, cubicHamiltonianField, quadraticForm2]

private theorem cubic_term_over_unit {f g : Plane → ℝ}
    (hf : f =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3))
    (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0) :
    (fun z => f z / g z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3) := by
  simpa only [div_eq_mul_inv, mul_one, Pi.inv_apply] using!
    hf.mul (hg.inv₀ hg0).isBigO

theorem cubicXXYFlow_jet (b : ℝ) :
    (fun z => cubicXXYFlow b z - z - cubicHamiltonianField 0 b 0 0 z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3) := by
  have hx : (fun z : Plane => z.1) =O[𝓝 (0 : Plane)] (fun z => ‖z‖) :=
    (isBigO_fst_prod' (f' := fun z : Plane => z)).norm_right
  have hy : (fun z : Plane => z.2) =O[𝓝 (0 : Plane)] (fun z => ‖z‖) :=
    (isBigO_snd_prod' (f' := fun z : Plane => z)).norm_right
  have hc : ContinuousAt (fun z : Plane => 1 - b * z.1) 0 := by fun_prop
  have he : (1 - b * (0 : Plane).1) ≠ 0 := by simp
  have h₁ : (fun z : Plane => b ^ 2 * z.1 ^ 3 / (1 - b * z.1))
      =O[𝓝 0] (fun z => ‖z‖ ^ 3) :=
    cubic_term_over_unit ((hx.pow 3).const_mul_left (b ^ 2)) hc he
  have h₂ : (fun z : Plane => b ^ 2 * z.1 ^ 2 * z.2)
      =O[𝓝 0] (fun z => ‖z‖ ^ 3) := by
    convert ((hx.pow 2).mul hy).const_mul_left (b ^ 2) using 1
    · funext z; ring
    · funext z; ring
  refine (h₁.prod_left h₂).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hc.eventually_ne he] with z hz
  apply Prod.ext
  all_goals simp [cubicXXYFlow, cubicHamiltonianField, quadraticForm2]
  · field_simp
    ring
  · ring

theorem cubicXYYFlow_jet (c : ℝ) :
    (fun z => cubicXYYFlow c z - z - cubicHamiltonianField 0 0 c 0 z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3) := by
  have hx : (fun z : Plane => z.1) =O[𝓝 (0 : Plane)] (fun z => ‖z‖) :=
    (isBigO_fst_prod' (f' := fun z : Plane => z)).norm_right
  have hy : (fun z : Plane => z.2) =O[𝓝 (0 : Plane)] (fun z => ‖z‖) :=
    (isBigO_snd_prod' (f' := fun z : Plane => z)).norm_right
  have hc : ContinuousAt (fun z : Plane => 1 + c * z.2) 0 := by fun_prop
  have he : (1 + c * (0 : Plane).2) ≠ 0 := by simp
  have h₁ : (fun z : Plane => c ^ 2 * z.1 * z.2 ^ 2)
      =O[𝓝 0] (fun z => ‖z‖ ^ 3) := by
    convert (hx.mul (hy.pow 2)).const_mul_left (c ^ 2) using 1
    · funext z; ring
    · funext z; ring
  have h₂ : (fun z : Plane => c ^ 2 * z.2 ^ 3 / (1 + c * z.2))
      =O[𝓝 0] (fun z => ‖z‖ ^ 3) :=
    cubic_term_over_unit ((hy.pow 3).const_mul_left (c ^ 2)) hc he
  refine (h₁.prod_left h₂).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hc.eventually_ne he] with z hz
  apply Prod.ext
  all_goals simp [cubicXYYFlow, cubicHamiltonianField, quadraticForm2]
  · ring
  · field_simp
    ring

theorem cubic_jet_composition {f g : Plane → Plane} (a b c d a' b' c' d' : ℝ)
    (hf : (fun z => f z - z - cubicHamiltonianField a b c d z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3))
    (hg : (fun z => g z - z - cubicHamiltonianField a' b' c' d' z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3))
    :
    (fun z => f (g z) - z - cubicHamiltonianField (a + a') (b + b') (c + c') (d + d') z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3) := by
  have hg₁ := order_two_linear_bound hg (cubicHamiltonianField_isBigO a' b' c' d')
  have hgc := hg₁.trans_tendsto tendsto_norm_zero
  have hd := order_two_error hg (cubicHamiltonianField_isBigO a' b' c' d')
  have hq := cubicHamiltonianField_comp_error a b c d hg₁ hd
  convert order_two_composition hf hg hgc hg₁ hq using 1
  funext z
  apply Prod.ext <;> simp [cubicHamiltonianField, quadraticForm2] <;> ring

/-- The explicit canonical transformation has exactly the desired quadratic jet. -/
theorem cubicCanonical_jet (a b c d : ℝ) :
    (fun z => cubicCanonical a b c d z - z - cubicHamiltonianField a b c d z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 3) := by
  have hAB := cubic_jet_composition 0 b 0 0 a 0 0 0 (cubicXXYFlow_jet b) (cubicXFlow_jet a)
  simp only [zero_add, add_zero] at hAB
  have hABC := cubic_jet_composition 0 0 c 0 a b 0 0 (cubicXYYFlow_jet c) hAB
  simp only [zero_add, add_zero] at hABC
  have hABCD := cubic_jet_composition 0 0 0 d a b c 0 (cubicYFlow_jet d) hABC
  simpa only [zero_add, add_zero, cubicCanonical] using hABCD

end HYM034.Foundation.Construction
