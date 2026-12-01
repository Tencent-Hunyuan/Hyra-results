module

public import HYM034.Foundation.Proofs.HamiltonianShears
public import HYM034.Foundation.Proofs.AnalyticLeading

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem scalar_power_difference_order
    {E : Type*} [NormedAddCommGroup E] {𝕜 : Type*} [NormedField 𝕜]
    {u v : E → 𝕜} {r : ℕ}
    (hu : u =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hv : v =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hd : (fun x => u x - v x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ r)) (k : ℕ) :
    (fun x => u x ^ (k + 1) - v x ^ (k + 1))
      =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (r + k)) := by
  induction k with
  | zero => simpa only [zero_add, add_zero, pow_one] using hd
  | succ k ih =>
    have h₁ : (fun x => u x * (u x ^ (k + 1) - v x ^ (k + 1)))
        =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (r + (k + 1))) := by
      convert hu.mul ih using 1
      funext x
      simp only [pow_add, pow_succ]
      ring
    have h₂ : (fun x => (u x - v x) * v x ^ (k + 1))
        =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (r + (k + 1))) := by
      simpa only [pow_add] using hd.mul (hv.pow (k + 1))
    convert h₁.add h₂ using 1
    funext x
    simp only [pow_succ]
    ring

section

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ}

theorem homogeneous_jet_error {f q : E → E}
    (hf : (fun x => f x - x - q x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (n + 1)))
    (hq : q =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ n)) :
    (fun x => f x - x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ n) := by
  convert (hf.trans (norm_pow_isBigO_of_le (Nat.le_succ n))).add hq using 1
  funext x
  abel

theorem homogeneous_jet_linear_bound {f q : E → E} (hn : 1 ≤ n)
    (hf : (fun x => f x - x - q x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (n + 1)))
    (hq : q =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ n)) :
    f =O[𝓝 (0 : E)] (fun x => ‖x‖) := by
  have hd := (homogeneous_jet_error hf hq).trans (norm_pow_isBigO_of_le hn)
  have hid := (isBigO_refl (fun x : E => x) (𝓝 0)).norm_right
  simp only [pow_one] at hd
  convert hd.add hid using 1
  funext x
  abel

theorem homogeneous_jet_composition {f g q r : E → E}
    (hf : (fun x => f x - x - q x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (n + 1)))
    (hg : (fun x => g x - x - r x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (n + 1)))
    (hgc : Tendsto g (𝓝 0) (𝓝 0))
    (hg₁ : g =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hq : (fun x => q (g x) - q x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (n + 1))) :
    (fun x => f (g x) - x - (q x + r x))
      =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ (n + 1)) := by
  have hfg := (hf.comp_tendsto hgc).trans (hg₁.norm_left.pow (n + 1))
  convert (hfg.add hq).add hg using 1
  funext x
  simp only [Function.comp_apply]
  abel

end

/-- Substituting a map tangent to the identity at order `n` into a degree-`n`
Hamiltonian shear field changes it only at strictly higher order. -/
theorem homogeneousShearField_comp_error (l m a : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {g : Plane → Plane}
    (hg : g =O[𝓝 (0 : Plane)] (fun x => ‖x‖))
    (hd : (fun x => g x - x) =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ n)) :
    (fun x => homogeneousShearField l m a n (g x) - homogeneousShearField l m a n x)
      =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ (n + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hl : linearForm2 l m =O[𝓝 (0 : Plane)] (fun x => ‖x‖) := by
    convert ((linearForm2L l m).isBigO_id (𝓝 0)).norm_right using 1
    funext z
    exact (linearForm2L_apply l m z).symm
  have hlg : (fun x => linearForm2 l m (g x)) =O[𝓝 (0 : Plane)] (fun x => ‖x‖) :=
    ((linearForm2L l m).isBigO_comp g (𝓝 0)).trans hg
  have hld : (fun x => linearForm2 l m (g x) - linearForm2 l m x)
      =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ (k + 1)) := by
    have hh := ((linearForm2L l m).isBigO_comp (fun x => g x - x) (𝓝 0)).trans hd
    simpa only [map_sub, linearForm2L_apply] using hh
  have hp := (scalar_power_difference_order hlg hl hld k).trans
    (norm_pow_isBigO_of_le (show (k + 1) + 1 ≤ (k + 1) + k by omega))
  convert (hp.const_mul_left (a * m)).prod_left (hp.const_mul_left (-a * l)) using 1
  funext x
  ext <;> simp [homogeneousShearField] <;> ring

end HYM034.Foundation.Construction
