import HYM080.DensityEnvelope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Joint continuity at positive time of convolution against bounded Borel data. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace HYM080

theorem heat_local_window {n : ℕ} {w₀ : ℝ × (Transverse n × ℝ)} (ht₀ : 0 < w₀.1) :
    ∀ᶠ w : ℝ × (Transverse n × ℝ) in 𝓝 w₀,
      w.1 ∈ Icc (w₀.1 / 2) (w₀.1 + 1) ∧ ‖w.2‖ ≤ ‖w₀.2‖ + 1 := by
  have hlo : ∀ᶠ w : ℝ × (Transverse n × ℝ) in 𝓝 w₀, w₀.1 / 2 < w.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds (by linarith))
  have hhi : ∀ᶠ w : ℝ × (Transverse n × ℝ) in 𝓝 w₀, w.1 < w₀.1 + 1 :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds (by linarith))
  have hr : ∀ᶠ w : ℝ × (Transverse n × ℝ) in 𝓝 w₀, ‖w.2‖ < ‖w₀.2‖ + 1 :=
    continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hlo, hhi, hr] with w hw hw' hw''
  exact ⟨⟨hw.le, hw'.le⟩, hw''.le⟩

theorem heatDensity_continuousAt_pos {n : ℕ} {w₀ : ℝ × (Transverse n × ℝ)}
    (ht₀ : 0 < w₀.1) (y : Transverse n × ℝ) :
    ContinuousAt (fun w : ℝ × (Transverse n × ℝ) => heatDensity w.1 w.2.1 w.2.2 y) w₀ := by
  let radial := fun w : ℝ × (Transverse n × ℝ) =>
    (Real.sqrt (4 * Real.pi * w.1))⁻¹ ^ (n+1) *
      Real.exp (-(‖y.1 - w.2.1‖ ^ 2 + (y.2 - w.2.2)^2) / (4*w.1))
  have hradial : ContinuousAt radial w₀ := by
    dsimp [radial]
    fun_prop (disch := positivity)
  apply hradial.congr_of_eventuallyEq
  have hp : ∀ᶠ w : ℝ × (Transverse n × ℝ) in 𝓝 w₀, 0 < w.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds ht₀)
  filter_upwards [hp] with w hw
  exact heatDensity_eq_radial hw _ _ _

theorem integral_kernel_smul_continuousAt
    {P X G : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p₀ : P} {K : P → X → G} {v : X → ℝ} {B : ℝ}
    (hvm : AEMeasurable v μ) (hv : ∀ y, ‖v y‖ ≤ B)
    (hkm : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (K p) μ)
    (hkc : ∀ y, ContinuousAt (fun p => K p y) p₀)
    (hdom : ∃ b : X → ℝ, Integrable b μ ∧ ∀ᶠ p in 𝓝 p₀, ∀ y, ‖K p y‖ ≤ b y) :
    ContinuousAt (fun p => ∫ y, v y • K p y ∂μ) p₀ := by
  obtain ⟨b, hb, hbp⟩ := hdom
  apply continuousAt_of_dominated (bound := fun y => B * b y)
  · filter_upwards [hkm] with p hp
    exact hvm.aestronglyMeasurable.smul hp
  · filter_upwards [hbp] with p hp
    exact ae_of_all _ fun y => (norm_smul (v y) (K p y)).le.trans
      (mul_le_mul (hv y) (hp y) (norm_nonneg _) ((norm_nonneg (v y)).trans (hv y)))
  · exact hb.const_mul B
  · exact ae_of_all _ fun y => continuousAt_const.smul (hkc y)

/-- Joint continuity for an arbitrary bounded Borel datum at every positive time.
The datum stays fixed in the integral; all parameter dependence belongs to
the translated Gaussian density. -/
theorem heat_continuousAt_pos {n : ℕ} {v : Transverse n → ℝ → ℝ} {B : ℝ}
    (hv : AEMeasurable (Function.uncurry v) volume) (hb : ∀ p z, ‖v p z‖ ≤ B)
    {w₀ : ℝ × (Transverse n × ℝ)} (ht₀ : 0 < w₀.1) :
    ContinuousAt (fun w : ℝ × (Transverse n × ℝ) => heat w.1 v w.2.1 w.2.2) w₀ := by
  obtain ⟨b, hbi, hbp⟩ := exists_heatDensity_dominator n 0
    (τ := w₀.1 / 2) (T := w₀.1 + 1) (R := ‖w₀.2‖+1)
    (by linarith) (by linarith) (by positivity)
  let K := fun (w : ℝ × (Transverse n × ℝ)) (y : Transverse n × ℝ) =>
    heatDensity w.1 w.2.1 w.2.2 y
  have hdom : ∃ d : Transverse n × ℝ → ℝ, Integrable d volume ∧
      ∀ᶠ w in 𝓝 w₀, ∀ y, ‖K w y‖ ≤ d y := by
    refine ⟨b, hbi, ?_⟩
    filter_upwards [heat_local_window ht₀] with w hw y
    have ht : 0 < w.1 := (half_pos ht₀).trans_le hw.1.1
    simpa [K, Real.norm_eq_abs, abs_of_pos (heatDensity_pos ht _ _ y)] using
      hbp w.1 hw.1 w.2 hw.2 y
  have hcont := integral_kernel_smul_continuousAt (K := K) hv (fun y => hb y.1 y.2)
    (Eventually.of_forall fun w => (heatDensity_measurable w.1 w.2.1 w.2.2).aestronglyMeasurable)
    (fun y => heatDensity_continuousAt_pos ht₀ y) hdom
  apply hcont.congr_of_eventuallyEq
  filter_upwards [heat_local_window ht₀] with w hw
  have ht := (half_pos ht₀).trans_le hw.1.1
  simpa [K, Function.uncurry, smul_eq_mul, mul_comm] using
    heat_eq_integral_density ht v w.2.1 w.2.2

theorem heat_continuousOn_pos {n : ℕ} {v : Transverse n → ℝ → ℝ} {B : ℝ}
    (hv : AEMeasurable (Function.uncurry v) volume) (hb : ∀ p z, ‖v p z‖ ≤ B) :
    ContinuousOn (fun w : ℝ × (Transverse n × ℝ) => heat w.1 v w.2.1 w.2.2) {w | 0 < w.1} :=
  fun _ ht => (heat_continuousAt_pos hv hb ht).continuousWithinAt

end HYM080
