module

public import HYM034.Foundation.Proofs.RadiusLimits

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Every hypothesis here is a fixed positive constant or a positive sequence
converging to zero. The eleven conclusions are the actual margins and Newton
smallness conditions, not new assumptions about the initial curves. -/
theorem radius_smallness {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hrp : ∀ n, 0 < r n) {D δ N g τ C N₀ : ℝ}
    (_hD : 0 < D) (_hδ : 0 < δ) (hN : 0 < N) (hg : 0 < g)
    (hτ : 0 < τ) (_hC : 0 < C) :
    ∀ᶠ n in atTop,
      let R := r n
      let G := N*(1+(g*R^2)⁻¹)
      let L := radiusShear N g R
      let B := kamCorrectionBound (D*R^2) δ 2 G L τ
      let A := kamErrorBound (D*R^2) δ 2 G L τ + 1
      let ε := C*R^44
      2*C*R+2*R^10 ≤ 1/4 ∧
      7*C*R+7*R^10 ≤ 1/4 ∧
      N₀*R+R^10 ≤ N ∧
      4*N*R^8 ≤ g ∧
      shearPerturbationBound N (g*R^2) (R^10) (R^10) ≤ 1 ∧
      shearPerturbationBound N (g*R^2) (R^10) (R^10) ≤ τ ∧
      A*16*ε ≤ 1/2 ∧
      B*ε ≤ 1/28 ∧
      2*G*fourierDerivativeBound 1 (2*δ)*ε ≤ 1/2 ∧
      2*B*ε ≤ R^10 ∧
      2*(fourierDerivativeBound 1 δ*B)*ε ≤ R^10 := by
  have hn (n : ℕ) : r n ≠ 0 := ne_of_gt (hrp n)
  have hp := radius_scaled_products_tendsto hr hn D δ N g τ C
  have hpert := radius_perturbation_tendsto hr hn N g
  have hp10 : Tendsto (fun n => (r n)^10) atTop (𝓝 0) := by simpa using hr.pow 10
  have hp8 : Tendsto (fun n => (r n)^8) atTop (𝓝 0) := by simpa using hr.pow 8
  have hp44 : Tendsto (fun n => C*(r n)^44) atTop (𝓝 0) := by simpa using (hr.pow 44).const_mul C
  have h1 : ∀ᶠ n in atTop, 2*C*r n+2*(r n)^10 ≤ 1/4 := by
    have hh := (hr.const_mul (2*C)).add (hp10.const_mul 2)
    have he := hh.eventually (gt_mem_nhds (show 2*C*0+2*0 < (1:ℝ)/4 by norm_num))
    exact he.mono (fun n h => h.le)
  have h2 : ∀ᶠ n in atTop, 7*C*r n+7*(r n)^10 ≤ 1/4 := by
    have hh := (hr.const_mul (7*C)).add (hp10.const_mul 7)
    have he := hh.eventually (gt_mem_nhds (show 7*C*0+7*0 < (1:ℝ)/4 by norm_num))
    exact he.mono (fun n h => h.le)
  have h3 : ∀ᶠ n in atTop, N₀*r n+(r n)^10 ≤ N := by
    have hh := (hr.const_mul N₀).add hp10
    exact (hh.eventually (gt_mem_nhds (by simpa using hN))).mono (fun n h => h.le)
  have h4 : ∀ᶠ n in atTop, 4*N*(r n)^8 ≤ g := by
    exact ((hp8.const_mul (4*N)).eventually (gt_mem_nhds (by simpa using hg))).mono (fun n h => h.le)
  have h5 := (hpert.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).mono (fun n h => h.le)
  have h6 := (hpert.eventually (gt_mem_nhds hτ)).mono (fun n h => h.le)
  have h7 := (((hp.2.1.add hp44).mul_const 16).eventually
    (gt_mem_nhds (show ((0:ℝ)+0)*16 < 1/2 by norm_num))).mono (fun n h => h.le)
  have h8 := (hp.1.eventually (gt_mem_nhds (show (0:ℝ)<1/28 by norm_num))).mono (fun n h => h.le)
  have h9 := ((hp.2.2.2.const_mul (2*fourierDerivativeBound 1 (2*δ))).eventually
    (gt_mem_nhds (show (2*fourierDerivativeBound 1 (2*δ))*0 < (1:ℝ)/2 by norm_num))).mono (fun n h => h.le)
  have h10 := ((hp.2.2.1.const_mul 2).eventually
    (gt_mem_nhds (show (2:ℝ)*0<1 by norm_num))).mono (fun n h => h.le)
  have h11 := ((hp.2.2.1.const_mul (2*fourierDerivativeBound 1 δ)).eventually
    (gt_mem_nhds (show (2*fourierDerivativeBound 1 δ)*0 < (1:ℝ) by norm_num))).mono (fun n h => h.le)
  filter_upwards [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] with n h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  dsimp only
  refine ⟨h1,h2,h3,h4,h5,h6,?_,h8,?_,?_,?_⟩
  · convert h7 using 1; ring
  · convert h9 using 1; ring
  · have hp10pos : 0 < (r n)^10 := pow_pos (hrp n) _
    have he := (div_le_iff₀ hp10pos).mp (show
        (2*kamCorrectionBound (D*(r n)^2) δ 2 (N*(1+(g*(r n)^2)⁻¹))
          (radiusShear N g (r n)) τ*(C*(r n)^44))/(r n)^10 ≤ 1 by
        simpa only [mul_div_assoc, mul_assoc] using h10)
    simpa only [one_mul] using he
  · have hp10pos : 0 < (r n)^10 := pow_pos (hrp n) _
    have he := (div_le_iff₀ hp10pos).mp (show
        (2*(fourierDerivativeBound 1 δ*kamCorrectionBound (D*(r n)^2) δ 2
          (N*(1+(g*(r n)^2)⁻¹)) (radiusShear N g (r n)) τ)*(C*(r n)^44))/(r n)^10 ≤ 1 by
        simpa only [mul_div_assoc, mul_assoc] using h11)
    simpa only [one_mul] using he

end HYM034.Foundation.Construction
