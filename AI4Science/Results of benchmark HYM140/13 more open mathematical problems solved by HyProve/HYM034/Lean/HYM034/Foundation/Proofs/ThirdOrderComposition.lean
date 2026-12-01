module

public import HYM034.Foundation.Proofs.NormalizedMap

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem product_difference_order
    {E : Type*} [NormedAddCommGroup E] {𝕜 : Type*} [NormedField 𝕜]
    {u v u₀ v₀ : E → 𝕜} {n : ℕ}
    (hu : u =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hv₀ : v₀ =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hdu : (fun x => u x - u₀ x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ n))
    (hdv : (fun x => v x - v₀ x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ n)) :
    (fun x => u x * v x - u₀ x * v₀ x) =O[𝓝 (0 : E)]
      (fun x => ‖x‖ ^ (n + 1)) := by
  have h₁ : (fun x => u x * (v x - v₀ x)) =O[𝓝 (0 : E)]
      (fun x => ‖x‖ ^ (n + 1)) := by
    simpa only [pow_succ, mul_comm] using hu.mul hdv
  have h₂ : (fun x => (u x - u₀ x) * v₀ x) =O[𝓝 (0 : E)]
      (fun x => ‖x‖ ^ (n + 1)) := by
    simpa only [pow_succ] using hdu.mul hv₀
  convert h₁.add h₂ using 1
  funext x
  ring

theorem triple_product_difference
    {E : Type*} [NormedAddCommGroup E] {𝕜 : Type*} [NormedField 𝕜]
    {u v w u₀ v₀ w₀ : E → 𝕜}
    (hu : u =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hu₀ : u₀ =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hv₀ : v₀ =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hw : w =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hdu : (fun x => u x - u₀ x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 2))
    (hdv : (fun x => v x - v₀ x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 2))
    (hdw : (fun x => w x - w₀ x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 2)) :
    (fun x => u x * v x * w x - u₀ x * v₀ x * w₀ x)
      =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 4) := by
  have h₁ : (fun x => (u x * v x - u₀ x * v₀ x) * w x)
      =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 4) := by
    convert (quadratic_product_difference hu hv₀ hdu hdv).mul hw using 1
    funext x
    ring
  have h₂ : (fun x => u₀ x * v₀ x * (w x - w₀ x))
      =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 4) := by
    convert (hu₀.mul hv₀).mul hdw using 1
    funext x
    ring
  convert h₁.add h₂ using 1
  funext x
  ring

theorem product_second_order_expansion
    {E : Type*} [NormedAddCommGroup E] {𝕜 : Type*} [NormedField 𝕜]
    {u v u₀ v₀ h k : E → 𝕜}
    (hu₀ : u₀ =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hv₀ : v₀ =O[𝓝 (0 : E)] (fun x => ‖x‖))
    (hdu : (fun x => u x - u₀ x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 2))
    (hdv : (fun x => v x - v₀ x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 2))
    (hru : (fun x => u x - u₀ x - h x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 3))
    (hrv : (fun x => v x - v₀ x - k x) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 3)) :
    (fun x => u x * v x - u₀ x * v₀ x - u₀ x * k x - h x * v₀ x)
      =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 4) := by
  have h₁ : (fun x => (u x - u₀ x) * (v x - v₀ x))
      =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 4) := by
    convert hdu.mul hdv using 1
    funext x
    ring
  have h₂ : (fun x => u₀ x * (v x - v₀ x - k x))
      =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 4) := by
    convert hu₀.mul hrv using 1
    funext x
    ring
  have h₃ : (fun x => (u x - u₀ x - h x) * v₀ x)
      =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ 4) := by
    convert hru.mul hv₀ using 1
    funext x
    ring
  convert (h₁.add h₂).add h₃ using 1
  funext x
  ring

theorem complex_conj_isBigO {E : Type*} [NormedAddCommGroup E]
    {g : E → ℂ} {r : E → ℝ} (hg : g =O[𝓝 (0 : E)] r) :
    (fun x => star (g x)) =O[𝓝 (0 : E)] r :=
  (Complex.conjCLE.isBigO_comp g (𝓝 0)).trans hg

theorem complexQuadratic_linearized_error (a b c : ℂ) {g h : ℂ → ℂ}
    (hd : (fun z => g z - z) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 2))
    (hr : (fun z => g z - z - h z) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3)) :
    (fun z => (a * (g z) ^ 2 + b * g z * star (g z) + c * (star (g z)) ^ 2) -
      (a * z ^ 2 + b * z * star z + c * (star z) ^ 2) -
      ((2 * a * z + b * star z) * h z + (b * z + 2 * c * star z) * star (h z)))
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
  have hz : (fun z : ℂ => z) =O[𝓝 0] (fun z => ‖z‖) :=
    (isBigO_refl (fun z : ℂ => z) (𝓝 0)).norm_right
  have hs := complex_conj_isBigO hz
  have hds : (fun z => star (g z) - star z) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 2) := by
    simpa only [star_sub] using complex_conj_isBigO hd
  have hrs : (fun z => star (g z) - star z - star (h z))
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3) := by
    simpa only [star_sub] using complex_conj_isBigO hr
  have hxx := product_second_order_expansion hz hz hd hd hr hr
  have hxy := product_second_order_expansion hz hs hd hds hr hrs
  have hyy := product_second_order_expansion hs hs hds hds hrs hrs
  convert ((hxx.const_mul_left a).add (hxy.const_mul_left b)).add
    (hyy.const_mul_left c) using 1
  funext z
  ring

theorem complexQuadratic_difference_order (a b c : ℂ) {g g₀ : ℂ → ℂ} {n : ℕ}
    (hg : g =O[𝓝 (0 : ℂ)] (fun z => ‖z‖))
    (hg₀ : g₀ =O[𝓝 (0 : ℂ)] (fun z => ‖z‖))
    (hd : (fun z => g z - g₀ z) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ n)) :
    (fun z => (a * (g z) ^ 2 + b * g z * star (g z) + c * (star (g z)) ^ 2) -
      (a * (g₀ z) ^ 2 + b * g₀ z * star (g₀ z) + c * (star (g₀ z)) ^ 2))
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ (n + 1)) := by
  have hgs := complex_conj_isBigO hg
  have hg₀s := complex_conj_isBigO hg₀
  have hds : (fun z => star (g z) - star (g₀ z))
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ n) := by
    simpa only [star_sub] using complex_conj_isBigO hd
  have hxx := product_difference_order hg hg₀ hd hd
  have hxy := product_difference_order hg hg₀s hd hds
  have hyy := product_difference_order hgs hg₀s hds hds
  convert ((hxx.const_mul_left a).add (hxy.const_mul_left b)).add
    (hyy.const_mul_left c) using 1
  funext z
  ring

end HYM034.Foundation.Construction
