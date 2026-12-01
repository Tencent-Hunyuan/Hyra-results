module

public import HYM034.FourierAverage
public import HYM034.InitialCurves
public import HYM034.Foundation.Proofs.ChartCircleShear

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics MeasureTheory HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.KAM

def germDefect (F : Plane → Plane) (p : Polynomial ℝ) (χ : Plane → Plane) (z : Plane) : Plane :=
  F (χ z) - χ (rotationNormalForm (polynomialAngle p) z)

theorem analytic_germDefect {F : Plane → Plane} (hF : AnalyticAt ℝ F 0) {p : Polynomial ℝ} {χ : Plane → Plane}
    (ha : AnalyticAt ℝ χ 0) (h0 : χ 0 = 0) : AnalyticAt ℝ (germDefect F p χ) 0 := by
  have ht : AnalyticAt ℝ F (χ 0) := by simpa only [h0] using hF
  have hn := analyticAt_rotationNormalForm (analyticAt_polynomialAngle p) (0 : Plane)
  have hc : AnalyticAt ℝ χ (rotationNormalForm (polynomialAngle p) 0) := by simpa using ha
  exact (ht.comp ha).sub (hc.comp hn)

theorem germ_chain {F : Plane → Plane} {p : Polynomial ℝ} {χ : Plane → Plane} {z : Plane}
    (ha : DifferentiableAt ℝ χ z)
    (hb : DifferentiableAt ℝ χ (rotationNormalForm (polynomialAngle p) z))
    (ht : DifferentiableAt ℝ F (χ z)) :
    ∀ v, fderiv ℝ F (χ z) (fderiv ℝ χ z v) =
      fderiv ℝ χ (rotationNormalForm (polynomialAngle p) z)
        (fderiv ℝ (rotationNormalForm (polynomialAngle p)) z v) +
      fderiv ℝ (germDefect F p χ) z v := by
  have hn := (analyticAt_rotationNormalForm (analyticAt_polynomialAngle p) z).differentiableAt
  have hd := ((ht.hasFDerivAt.comp z ha.hasFDerivAt).sub
    (hb.hasFDerivAt.comp z hn.hasFDerivAt)).fderiv
  change fderiv ℝ (germDefect F p χ) z = _ at hd
  intro v
  rw [hd, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  abel

/-- Uniform local bounds used by the coordinate-change estimate. The
linearization error is cubic because the map defect is at least quartic. -/
theorem germ_bounds {F : Plane → Plane} (hF : AnalyticAt ℝ F 0) {p : Polynomial ℝ} {χ : Plane → Plane} {m : ℕ}
    (ha : AnalyticAt ℝ χ 0) (h0 : χ 0 = 0)
    (hω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z)
    (herr : germDefect F p χ =O[𝓝 (0 : Plane)] (fun z => ‖z‖^(m+4))) :
    ∃ D C δ : ℝ, 0 < D ∧ 0 < C ∧ 0 < δ ∧
      ∀ z : Plane, ‖z‖ < δ →
        AnalyticAt ℝ χ z ∧ AnalyticAt ℝ F (χ z) ∧
        AnalyticAt ℝ (germDefect F p χ) z ∧
        PreservesAreaForm (fderiv ℝ χ z) ∧
        ‖fderiv ℝ χ z‖ ≤ D ∧ ‖fderiv ℝ (germDefect F p χ) z‖ ≤ C*‖z‖^3 := by
  have hdef := analytic_germDefect (p := p) hF ha h0
  have hord : germDefect F p χ =O[𝓝 (0 : Plane)] (fun z => ‖z‖^(3+1)) :=
    herr.trans (norm_pow_isBigO_of_le (by omega : 3+1 ≤ m+4))
  obtain ⟨C,hC,δ₀,hδ₀,hb⟩ := order_bound_on_ball (analytic_fderiv_order hdef hord)
  let D := ‖fderiv ℝ χ 0‖+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hDb : ∀ᶠ z in 𝓝 (0 : Plane), ‖fderiv ℝ χ z‖ < D :=
    ha.fderiv.continuousAt.norm.eventually_lt_const (by dsimp [D]; linarith)
  have hχt : Tendsto χ (𝓝 (0 : Plane)) (𝓝 0) := by simpa only [h0] using ha.continuousAt.tendsto
  have he : ∀ᶠ z in 𝓝 (0 : Plane),
      AnalyticAt ℝ χ z ∧ AnalyticAt ℝ F (χ z) ∧
      AnalyticAt ℝ (germDefect F p χ) z ∧
      PreservesAreaForm (fderiv ℝ χ z) ∧ ‖fderiv ℝ χ z‖ ≤ D := by
    filter_upwards [ha.eventually_analyticAt, hχt.eventually hF.eventually_analyticAt,
      hdef.eventually_analyticAt, hω, hDb] with z hz ht hd hw hn
    exact ⟨hz,ht,hd,hw.2,hn.le⟩
  obtain ⟨δ₁,hδ₁,he₁⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨D,C,min δ₀ δ₁,hD,hC,lt_min hδ₀ hδ₁,?_⟩
  intro z hz
  have hh := he₁ (y := z) (by simpa only [dist_zero_right] using hz.trans_le (min_le_right _ _))
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2,
    hb z (hz.trans_le (min_le_left _ _))⟩

def orbitShear (F : Plane → Plane) (χ : Plane → Plane) (r ξ x : ℝ) : ℝ :=
  reducedShear (fderiv ℝ F (χ (circlePoint r x)))
    (chartCircleTangent χ r x) (chartCircleTangent χ r (x+ξ))

def orbitError (F : Plane → Plane) (p : Polynomial ℝ) (χ : Plane → Plane) (r ξ x : ℝ) : ℝ :=
  (frameCoordinates (chartCircleTangent χ r (x+ξ))
    (fderiv ℝ (germDefect F p χ) (circlePoint r x)
      (normalCompanion (angularTangent (2*Real.pi) (circlePoint r x)) -
        chartCircleCoefficient χ r x • angularTangent (2*Real.pi) (circlePoint r x)))).1

theorem orbit_identity {F : Plane → Plane} {p : Polynomial ℝ} {χ : Plane → Plane} {r ξ x : ℝ}
    (hr : r ≠ 0) (hξ : actionFrequency p (r^2/2) = 2*Real.pi*ξ)
    (hA : PreservesFormAt areaForm χ (circlePoint r x))
    (hB : PreservesFormAt areaForm χ (circlePoint r (x+ξ)))
    (hT : DifferentiableAt ℝ F (χ (circlePoint r x))) :
    orbitShear F χ r ξ x = normalCircleShear p r +
      chartCircleCoefficient χ r (x+ξ) - chartCircleCoefficient χ r x +
      orbitError F p χ r ξ x := by
  have hN := rotationNormalForm_preserves_area
    (fun t => (analyticAt_polynomialAngle p t).differentiableAt) (circlePoint r x)
  have hv := angularTangent_ne_zero (by positivity : (2*Real.pi:ℝ) ≠ 0) (circlePoint_ne_zero hr x)
  have hw := angularTangent_ne_zero (by positivity : (2*Real.pi:ℝ) ≠ 0) (circlePoint_ne_zero hr (x+ξ))
  have he : ∀ z, fderiv ℝ F (χ (circlePoint r x)) (fderiv ℝ χ (circlePoint r x) z) =
      fderiv ℝ χ (circlePoint r (x+ξ))
        (fderiv ℝ (rotationNormalForm (polynomialAngle p)) (circlePoint r x) z) +
      fderiv ℝ (germDefect F p χ) (circlePoint r x) z := by
    have hB' : DifferentiableAt ℝ χ (rotationNormalForm (polynomialAngle p) (circlePoint r x)) := by
      rw [rotationNormalForm_circlePoint p r x ξ hξ]
      exact hB.1
    simpa only [rotationNormalForm_circlePoint p r x ξ hξ] using germ_chain hA.1 hB' hT
  have h := reducedShear_change_coordinates hA.2 hB.2 hN.2 hv hw
    (rotationNormalForm_circle_tangent p r x ξ hξ) he
  have hS := normal_form_circle_shear p hr x
  rw [rotationNormalForm_circlePoint p r x ξ hξ] at hS
  rw [hS] at h
  exact h

theorem orbit_control {F : Plane → Plane} {p : Polynomial ℝ} {χ : Plane → Plane} {r ξ D C : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hξ : actionFrequency p (r^2/2) = 2*Real.pi*ξ)
    (hdata : ∀ x : ℝ,
      AnalyticAt ℝ χ (circlePoint r x) ∧
      AnalyticAt ℝ F (χ (circlePoint r x)) ∧
      AnalyticAt ℝ (germDefect F p χ) (circlePoint r x) ∧
      PreservesAreaForm (fderiv ℝ χ (circlePoint r x)) ∧
      ‖fderiv ℝ χ (circlePoint r x)‖ ≤ D ∧
      ‖fderiv ℝ (germDefect F p χ) (circlePoint r x)‖ ≤ C*r^3) :
    Continuous (chartCircleCoefficient χ r) ∧
    Continuous (orbitError F p χ r ξ) ∧
    (∀ x, orbitShear F χ r ξ x = normalCircleShear p r +
      chartCircleCoefficient χ r (x+ξ) - chartCircleCoefficient χ r x +
      orbitError F p χ r ξ x) ∧
    (∀ x, |orbitError F p χ r ξ x| ≤ shearErrorConstant D 10 C * r) := by
  let v := fun x => angularTangent (2*Real.pi) (circlePoint r x)
  let A := fun x => fderiv ℝ χ (circlePoint r x)
  let E := fun x => fderiv ℝ (germDefect F p χ) (circlePoint r x)
  have hv : Continuous v := by dsimp [v,angularTangent,circlePoint]; fun_prop
  have hA : Continuous A := continuous_iff_continuousAt.mpr (fun x =>
    (hdata x).1.fderiv.continuousAt.comp (circlePoint_continuous r).continuousAt)
  have hE : Continuous E := continuous_iff_continuousAt.mpr (fun x =>
    (hdata x).2.2.1.fderiv.continuousAt.comp (circlePoint_continuous r).continuousAt)
  have hn (x : ℝ) : v x ≠ 0 := angularTangent_ne_zero
    (by positivity) (circlePoint_ne_zero hr.ne' x)
  have hAn (x : ℝ) : A x (v x) ≠ 0 := area_preserving_nonzero (hdata x).2.2.2.1 (hn x)
  have hβ : Continuous (chartCircleCoefficient χ r) := continuous_frameChangeCoefficient hA hv hn hAn
  have hphys : Continuous (chartCircleTangent χ r) := hA.clm_apply hv
  have hphysShift : Continuous (fun x => chartCircleTangent χ r (x+ξ)) :=
    hphys.comp (continuous_id.add continuous_const)
  have he : Continuous (orbitError F p χ r ξ) :=
    continuous_frame_first hphysShift
      (hE.clm_apply ((continuous_normalCompanion hv hn).sub (hβ.smul hv)))
      (fun x => hAn (x+ξ))
  refine ⟨hβ,he,?_,?_⟩
  · intro x
    exact orbit_identity hr.ne' hξ
      ⟨(hdata x).1.differentiableAt,(hdata x).2.2.2.1⟩
      ⟨(hdata (x+ξ)).1.differentiableAt,(hdata (x+ξ)).2.2.2.1⟩
      (hdata x).2.1.differentiableAt
  · intro x
    have hvbound (t : ℝ) : ‖v t‖ ≤ 10*r :=
      (circle_tangent_bound hr.le t).trans (by nlinarith [Real.pi_lt_four])
    have hnormal (t : ℝ) : ‖normalCompanion (v t)‖ ≤ 10/r := by
      apply (circle_normal_bound hr t).trans
      have hh : (1:ℝ)/(2*Real.pi) ≤ 10 := by
        apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
        linarith [Real.pi_gt_three]
      simpa only [div_div] using div_le_div_of_nonneg_right hh hr.le
    exact frame_change_error_scaled hr hD (by norm_num) hC
      (hdata x).2.2.2.1 (hdata (x+ξ)).2.2.2.1 (hn x) (hn (x+ξ))
      (hdata x).2.2.2.2.1 (hdata (x+ξ)).2.2.2.2.1
      (hvbound x) (hnormal x) (hnormal (x+ξ)) (hdata x).2.2.2.2.2

private theorem normal_shear_lower {p : Polynomial ℝ} (hd : 0 < deriv (polynomialAngle p) 0) :
    ∃ δ > 0, ∀ r : ℝ, |r| < δ → deriv (polynomialAngle p) 0/(4*Real.pi^2) ≤ |normalCircleShear p r| := by
  have hhalf : deriv (polynomialAngle p) 0/(4*Real.pi^2) < |normalCircleShear p 0| := by
    have hpos : 0 < deriv (polynomialAngle p) 0/(2*Real.pi^2) := by positivity
    rw [normalCircleShear,zero_pow (by decide : 2 ≠ 0),neg_div,abs_neg,abs_of_pos hpos]
    convert half_lt_self hpos using 1
    ring
  have he := (continuous_normalCircleShear p).abs.continuousAt.tendsto.eventually (lt_mem_nhds hhalf)
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨δ,hδ,fun _ hr => (hh (by simpa [Real.dist_eq] using hr)).le⟩

theorem mean_twist {F : Plane → Plane} (hF : AnalyticAt ℝ F 0) {p : Polynomial ℝ} {χ : Plane → Plane} {m : ℕ}
    (hp : 0 < deriv (polynomialAngle p) 0)
    (ha : AnalyticAt ℝ χ 0) (h0 : χ 0 = 0)
    (hω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z)
    (herr : germDefect F p χ =O[𝓝 (0 : Plane)] (fun z => ‖z‖^(m+4))) :
    ∃ δ > 0, ∀ r ξ : ℝ, 0 < r → r < δ →
      actionFrequency p (r^2/2) = 2*Real.pi*ξ →
      deriv (polynomialAngle p) 0/(8*Real.pi^2) ≤ |∫ x in (0 : ℝ)..1, orbitShear F χ r ξ x| := by
  obtain ⟨D,C,δ₁,hD,hC,hδ₁,hbounds⟩ := germ_bounds hF ha h0 hω herr
  obtain ⟨δ₂,hδ₂,hS⟩ := normal_shear_lower hp
  let τ : ℝ := deriv (polynomialAngle p) 0/(8*Real.pi^2)
  let K := shearErrorConstant D 10 C
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hK : 0 ≤ K := by dsimp [K,shearErrorConstant]; positivity
  have hKp : 0 < K+1 := by linarith
  refine ⟨min δ₁ (min δ₂ (τ/(K+1))), lt_min hδ₁ (lt_min hδ₂ (div_pos hτ hKp)),?_⟩
  intro r ξ hr hrδ hξ
  have hr₁ : r < δ₁ := hrδ.trans_le (min_le_left _ _)
  have hr₂ : |r| < δ₂ := by
    rw [abs_of_pos hr]
    exact hrδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrK : K*r ≤ τ := by
    have hh := hrδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (lt_div_iff₀ hKp).mp hh
    nlinarith
  have hdata (x : ℝ) := hbounds (circlePoint r x)
    ((norm_circlePoint_le r x).trans_lt (by simpa only [abs_of_pos hr] using hr₁))
  have hdat (x : ℝ) :
      AnalyticAt ℝ χ (circlePoint r x) ∧
      AnalyticAt ℝ F (χ (circlePoint r x)) ∧
      AnalyticAt ℝ (germDefect F p χ) (circlePoint r x) ∧
      PreservesAreaForm (fderiv ℝ χ (circlePoint r x)) ∧
      ‖fderiv ℝ χ (circlePoint r x)‖ ≤ D ∧
      ‖fderiv ℝ (germDefect F p χ) (circlePoint r x)‖ ≤ C*r^3 := by
    refine ⟨(hdata x).1,(hdata x).2.1,(hdata x).2.2.1,(hdata x).2.2.2.1,
      (hdata x).2.2.2.2.1,(hdata x).2.2.2.2.2.trans ?_⟩
    gcongr
    simpa only [abs_of_pos hr] using norm_circlePoint_le r x
  obtain ⟨hβ,he,hid,her⟩ := orbit_control hr hD.le hC.le hξ hdat
  have hmean := shear_mean_error_bound hβ (chartCircleCoefficient_periodic χ r) he hid her
  have hSn := hS r hr₂
  have htwice : (deriv (polynomialAngle p) 0/(4*Real.pi^2):ℝ) = 2*τ := by dsimp [τ]; ring
  rw [htwice] at hSn
  change |normalCircleShear p r| - K*r ≤ _ at hmean
  change τ ≤ _
  linarith

end HYM034.KAM
