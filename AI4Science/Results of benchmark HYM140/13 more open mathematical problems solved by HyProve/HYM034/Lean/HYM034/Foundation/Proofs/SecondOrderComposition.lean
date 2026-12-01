module

public import HYM034.Foundation.Proofs.RealJets

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def quadraticForm2 (a b c : ℝ) (x : Plane) : ℝ :=
  a * x.1 ^ 2 + b * x.1 * x.2 + c * x.2 ^ 2

theorem quadraticForm2_isBigO (a b c : ℝ) :
    quadraticForm2 a b c =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ 2) := by
  have hx : (fun x : Plane => x.1) =O[𝓝 (0 : Plane)] (fun x => ‖x‖) :=
    (isBigO_fst_prod' (f' := fun x : Plane => x)).norm_right
  have hy : (fun x : Plane => x.2) =O[𝓝 (0 : Plane)] (fun x => ‖x‖) :=
    (isBigO_snd_prod' (f' := fun x : Plane => x)).norm_right
  have hxy : (fun x : Plane => x.1 * x.2) =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ 2) := by
    simpa only [pow_two] using hx.mul hy
  convert (((hx.pow 2).const_mul_left a).add (hxy.const_mul_left b)).add
    ((hy.pow 2).const_mul_left c) using 1
  funext x
  simp only [quadraticForm2]
  ring

theorem quadratic_product_difference {E : Type*} [NormedAddCommGroup E] {𝕜 : Type*} [NormedField 𝕜]
    {u v u₀ v₀ : E → 𝕜}
    (hu : u =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hv₀ : v₀ =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hdu : (fun x => u x - u₀ x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 2))
    (hdv : (fun x => v x - v₀ x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 2)) :
    (fun x => u x * v x - u₀ x * v₀ x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 3) := by
  have h₁ : (fun x => u x * (v x - v₀ x)) =O[𝓝 (0 : E)]
      (fun x => ‖x‖ ^ 3) := by
    convert hu.mul hdv using 1
    funext x
    ring
  have h₂ : (fun x => (u x - u₀ x) * v₀ x) =O[𝓝 (0 : E)]
      (fun x => ‖x‖ ^ 3) := by
    convert hdu.mul hv₀ using 1
    funext x
    ring
  convert h₁.add h₂ using 1
  funext x
  ring

theorem quadraticForm2_comp_error (a b c : ℝ) {g : Plane → Plane}
    (hg : g =O[𝓝 (0 : Plane)] (fun x => ‖x‖))
    (hd : (fun x => g x - x) =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ 2)) :
    (fun x => quadraticForm2 a b c (g x) - quadraticForm2 a b c x)
      =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ 3) := by
  have hx : (fun x : Plane => x.1) =O[𝓝 (0 : Plane)] (fun x => ‖x‖) :=
    (isBigO_fst_prod' (f' := fun x : Plane => x)).norm_right
  have hy : (fun x : Plane => x.2) =O[𝓝 (0 : Plane)] (fun x => ‖x‖) :=
    (isBigO_snd_prod' (f' := fun x : Plane => x)).norm_right
  have hgx := (isBigO_fst_prod' (f' := g)).trans hg
  have hgy := (isBigO_snd_prod' (f' := g)).trans hg
  have hdx : (fun x => (g x).1 - x.1) =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ 2) :=
    (isBigO_fst_prod' (f' := fun x => g x - x)).trans hd
  have hdy : (fun x => (g x).2 - x.2) =O[𝓝 (0 : Plane)] (fun x => ‖x‖ ^ 2) :=
    (isBigO_snd_prod' (f' := fun x => g x - x)).trans hd
  have hxx := quadratic_product_difference hgx hx hdx hdx
  have hxy := quadratic_product_difference hgx hy hdx hdy
  have hyy := quadratic_product_difference hgy hy hdy hdy
  convert ((hxx.const_mul_left a).add (hxy.const_mul_left b)).add
    (hyy.const_mul_left c) using 1
  funext x
  simp only [quadraticForm2]
  ring

section

variable {E : Type*} [NormedAddCommGroup E]

theorem order_two_composition {f g q r : E → E}
    (hf : (fun x => f x - x - q x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 3))
    (hg : (fun x => g x - x - r x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 3))
    (hgc : Tendsto g (𝓝 0) (𝓝 0))
    (hg₁ : g =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hq : (fun x => q (g x) - q x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 3)) :
    (fun x => f (g x) - x - (q x + r x)) =O[𝓝 (0 : E)]
      (fun x => ‖x‖ ^ 3) := by
  have hfg := (hf.comp_tendsto hgc).trans (hg₁.norm_left.pow 3)
  convert (hfg.add hq).add hg using 1
  funext x
  simp only [Function.comp_apply]
  abel

theorem order_two_error {f q : E → E}
    (hf : (fun x => f x - x - q x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 3))
    (hq : q =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 2)) :
    (fun x => f x - x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 2) := by
  have h₃₂ : (fun x : E => ‖x‖ ^ 3) =O[𝓝 0] (fun x => ‖x‖ ^ 2) :=
    (isLittleO_norm_pow_norm_pow (by norm_num : 2 < 3)).isBigO
  convert (hf.trans h₃₂).add hq using 1
  funext x
  abel

theorem order_two_linear_bound {f q : E → E}
    (hf : (fun x => f x - x - q x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 3))
    (hq : q =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 2)) :
    f =O[𝓝 (0 : E)] (fun x => ‖x‖) := by
  have hd := order_two_error hf hq
  have h₂₁ : (fun x : E => ‖x‖ ^ 2) =O[𝓝 0] (fun x => ‖x‖) :=
    (isLittleO_norm_pow_id (by norm_num : 1 < 2)).isBigO.norm_right
  have hid : (fun x : E => x) =O[𝓝 0] (fun x => ‖x‖) :=
    (isBigO_refl (fun x : E => x) (𝓝 0)).norm_right
  convert (hd.trans h₂₁).add hid using 1
  funext x
  abel

end

end HYM034.Foundation.Construction
