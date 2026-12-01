module

public import HYM034.Stability
public import HYM034.Foundation.Proofs.RadiusLimits

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.KAM

private theorem change_tends_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hn : ∀ n, r n ≠ 0) (M g : ℝ) (hg : g ≠ 0) :
    Tendsto (fun n => changeBound M 1 (g*(r n)^2) ((r n)^10) ((r n)^10)) atTop (𝓝 0) := by
  let f := fun x : ℝ => 8*M*(x^10 + 3*g⁻¹*x^8 + 6*g⁻¹^2*x^6 + 4*g⁻¹^3*x^4)
  have he x (hx : x ≠ 0) : changeBound M 1 (g*x^2) (x^10) (x^10) = f x := by
    dsimp [changeBound,f]
    field_simp
    ring
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have h := (hcont.tendsto 0).comp hr
  simpa [Function.comp_def,f,fun n => he (r n) (hn n)] using h

theorem radius_conditions {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n)
    {D δ g τ C N₀ R M : ℝ} (hg : 0 < g) (hτ : 0 < τ) (hR : 0 < R) :
    ∀ᶠ n in atTop,
      let x := r n
      let γ := g*x^2
      let N := 1+M
      let G := N*(1+γ⁻¹)
      let L := radiusShear N g x
      let B := kamCorrectionBound (D*x^2) δ 2 G L τ
      let A := (1+M)*kamErrorBound (D*x^2) δ 2 G L τ + 1
      let ε := C*x^44
      C*x+x^10 ≤ R/2 ∧ N₀*x+x^10 ≤ 1 ∧ 4*x^8 ≤ g ∧ γ ≤ 1 ∧
      changeBound M 1 γ (x^10) (x^10) ≤ τ ∧
      A*16*ε ≤ 1/2 ∧ B*ε ≤ R/2 ∧ 2*G*fourierDerivativeBound 1 (2*δ)*ε ≤ 1/2 ∧
      2*B*ε ≤ x^10 ∧ 2*(fourierDerivativeBound 1 δ*B)*ε ≤ x^10 := by
  have hn n := (hrp n).ne'
  have hs := radius_scaled_products_tendsto hr hn D δ (1+M) g τ C
  have h10 : Tendsto (fun n => (r n)^10) atTop (𝓝 0) := by simpa using hr.pow 10
  have h8 : Tendsto (fun n => (r n)^8) atTop (𝓝 0) := by simpa using hr.pow 8
  have h44 : Tendsto (fun n => C*(r n)^44) atTop (𝓝 0) := by simpa using (hr.pow 44).const_mul C
  have hdom := ((hr.const_mul C).add h10).eventually (gt_mem_nhds (show C*0+0<R/2 by linarith))
  have htan := ((hr.const_mul N₀).add h10).eventually (gt_mem_nhds (show N₀*0+0<1 by simp))
  have hgap := (h8.const_mul 4).eventually (gt_mem_nhds (show 4*0<g by linarith))
  have hsmallγ := ((hr.pow 2).const_mul g).eventually (gt_mem_nhds (show g*(0:ℝ)^2 < 1 by simp))
  have hchange := (change_tends_zero hr hn M g hg.ne').eventually (gt_mem_nhds hτ)
  have hquad := (((hs.2.1.const_mul (1+M)).add h44).mul_const 16).eventually
    (gt_mem_nhds (show ((1+M)*0+0)*16<1/2 by norm_num))
  have hsize := hs.1.eventually (gt_mem_nhds (half_pos hR))
  have hred := (hs.2.2.2.const_mul (2*fourierDerivativeBound 1 (2*δ))).eventually
    (gt_mem_nhds (show (2*fourierDerivativeBound 1 (2*δ))*0<1/2 by norm_num))
  have hEb := (hs.2.2.1.const_mul 2).eventually (gt_mem_nhds (show (2:ℝ)*0<1 by norm_num))
  have hHb := (hs.2.2.1.const_mul (2*fourierDerivativeBound 1 δ)).eventually
    (gt_mem_nhds (show (2*fourierDerivativeBound 1 δ)*0 < 1 by norm_num))
  filter_upwards [hdom,htan,hgap,hsmallγ,hchange,hquad,hsize,hred,hEb,hHb]
    with n hd ht hg' hγ hch hq hz he hE hH
  dsimp only
  refine ⟨hd.le,ht.le,hg'.le,hγ.le,hch.le,?_,hz.le,?_,?_,?_⟩
  · convert hq.le using 1; ring
  · convert he.le using 1; ring
  · have hh := (div_le_iff₀ (pow_pos (hrp n) 10)).mp (show
      (2*kamCorrectionBound (D*(r n)^2) δ 2 ((1+M)*(1+(g*(r n)^2)⁻¹))
        (radiusShear (1+M) g (r n)) τ*(C*(r n)^44))/(r n)^10 ≤ 1 by
      simpa only [mul_div_assoc,mul_assoc] using hE.le)
    simpa only [one_mul] using hh
  · have hh := (div_le_iff₀ (pow_pos (hrp n) 10)).mp (show
      (2*(fourierDerivativeBound 1 δ*kamCorrectionBound (D*(r n)^2) δ 2 ((1+M)*(1+(g*(r n)^2)⁻¹))
        (radiusShear (1+M) g (r n)) τ)*(C*(r n)^44))/(r n)^10 ≤ 1 by
      simpa only [mul_div_assoc,mul_assoc] using hH.le)
    simpa only [one_mul] using hh

theorem radius_shear_majorant {M g r : ℝ} (hM : 0 < M) (hg : 0 < g) (hr : 0 < r)
    (hγ : g*r^2 ≤ 1) : 4*M*(1+(g*r^2)⁻¹)^2 ≤ radiusShear (1+M) g r := by
  let u := (g*r^2)⁻¹
  have hu : 1 ≤ u := by
    change 1 ≤ (g*r^2)⁻¹
    simpa only [← one_div] using (one_le_div (by positivity : 0 < g*r^2)).mpr hγ
  have hu0 : 0 ≤ u := le_trans zero_le_one hu
  have hscalar : 8*M ≤ 80*(1+M)^2 := by nlinarith [sq_nonneg M]
  change 4*M*(1+u)^2 ≤ 80*((1+M)*(1+u))*(1+M)*u + 1
  calc
    _ = (4*M*(1+u))*(1+u) := by ring
    _ ≤ (4*M*(1+u))*(2*u) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (8*M)*((1+u)*u) := by ring
    _ ≤ (80*(1+M)^2)*((1+u)*u) := mul_le_mul_of_nonneg_right hscalar (by positivity)
    _ ≤ _ := by linarith only

end HYM034.KAM
