module

public import HYM034.Foundation.Proofs.RadiusBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

theorem scaled_power_tendsto_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hn : ∀ n, r n ≠ 0) {f : ℝ → ℝ} (hf : Continuous f)
    {k a : ℕ} (hka : k < a) :
    Tendsto (fun n => f (r n) / (r n)^k * (r n)^a) atTop (𝓝 0) := by
  have hp : 0 < a-k := Nat.sub_pos_of_lt hka
  have hh := (hf.continuousAt.tendsto.comp hr).mul (hr.pow (a-k))
  simp only [zero_pow (ne_of_gt hp), mul_zero] at hh
  apply hh.congr'
  filter_upwards [] with n
  rw [show a = k+(a-k) by omega, pow_add]
  field_simp [hn n]
  simp only [Nat.add_sub_cancel_left, Function.comp_apply]

/-- All Newton losses are dominated by a degree-44 initial defect. This
includes the degree-10 neighborhood needed to preserve the actual twist. -/
theorem radius_scaled_products_tendsto {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ n, r n ≠ 0)
    (D δ N g τ C : ℝ) :
    Tendsto (fun n => kamCorrectionBound (D*(r n)^2) δ 2
      (N*(1+(g*(r n)^2)⁻¹)) (radiusShear N g (r n)) τ * (C*(r n)^44)) atTop (𝓝 0) ∧
    Tendsto (fun n => kamErrorBound (D*(r n)^2) δ 2
      (N*(1+(g*(r n)^2)⁻¹)) (radiusShear N g (r n)) τ * (C*(r n)^44)) atTop (𝓝 0) ∧
    Tendsto (fun n => (kamCorrectionBound (D*(r n)^2) δ 2
      (N*(1+(g*(r n)^2)⁻¹)) (radiusShear N g (r n)) τ * (C*(r n)^44)) / (r n)^10) atTop (𝓝 0) ∧
    Tendsto (fun n => N*(1+(g*(r n)^2)⁻¹)*(C*(r n)^44)) atTop (𝓝 0) := by
  have hc : Continuous (fun x => scaledCorrection D δ N g τ x * C) :=
    (scaled_correction_continuous D δ N g τ).mul continuous_const
  have he : Continuous (fun x => scaledError D δ N g τ x * C) :=
    (scaled_error_continuous D δ N g τ).mul continuous_const
  have hg : Continuous (fun x => scaledFrame N g x * C) := by
    unfold scaledFrame; fun_prop
  refine ⟨?_,?_,?_,?_⟩
  · apply (scaled_power_tendsto_zero hr hn hc (k:=16) (a:=44) (by omega)).congr'
    filter_upwards [] with n
    rw [radius_correction_identity D δ N g τ (hn n)]
    ring
  · apply (scaled_power_tendsto_zero hr hn he (k:=32) (a:=44) (by omega)).congr'
    filter_upwards [] with n
    rw [radius_error_identity D δ N g τ (hn n)]
    ring
  · apply (scaled_power_tendsto_zero hr hn hc (k:=26) (a:=44) (by omega)).congr'
    filter_upwards [] with n
    rw [radius_correction_identity D δ N g τ (hn n)]
    field_simp [hn n]
  · apply (scaled_power_tendsto_zero hr hn hg (k:=2) (a:=44) (by omega)).congr'
    filter_upwards [] with n
    rw [radius_frame_identity N g (hn n)]
    ring

theorem radius_perturbation_tendsto {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ n, r n ≠ 0) (N g : ℝ) :
    Tendsto (fun n => shearPerturbationBound N (g*(r n)^2) ((r n)^10) ((r n)^10))
      atTop (𝓝 0) := by
  have hc : Continuous (fun x : ℝ =>
      2000*N^2*(g⁻¹)^2*x^6+160*N*(g⁻¹)^2*x^6+640*N^3*(g⁻¹)^3*x^4) := by fun_prop
  have h := hc.continuousAt.tendsto.comp hr
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [] with n
  exact (radius_perturbation_identity N g (hn n)).symm

end HYM034.Foundation.Construction
