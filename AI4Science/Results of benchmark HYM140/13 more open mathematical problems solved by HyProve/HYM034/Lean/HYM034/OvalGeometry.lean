module

public import HYM034.WeightedOvals
public import HYM034.Foundation.Proofs.CurveLinearTransform

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics Set HYM034.Foundation HYM034.Foundation.Construction HYM034.Fourier HYM034.KAM
open scoped Topology ContDiff
namespace HYM034.Weighted

theorem scale_bound {s C : ℝ} {X : ℝ → Plane} (h : CurveBound s X C) (a : ℝ) :
    CurveBound s (fun t => a • X t) (|a| * C) := ⟨h.1.scale a,h.2.scale a⟩

private theorem linear_bound {s B : ℝ} (hs : 0 ≤ s) {X : ℝ → Plane} (hX : CurveBound s X B)
    (L : Plane →L[ℝ] Plane) : CurveBound s (fun t => L (X t)) (2*‖L‖*B) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hX.norm_le hs 0)
  have h₁ : ‖L (1,0)‖ ≤ ‖L‖ := (L.le_opNorm _).trans (by norm_num [Prod.norm_def])
  have h₂ : ‖L (0,1)‖ ≤ ‖L‖ := (L.le_opNorm _).trans (by norm_num [Prod.norm_def])
  have eq (t : ℝ) : L (X t) = (X t).1 • L (1,0) + (X t).2 • L (0,1) := planeLinearMap_apply L _
  constructor
  · change HasBound s (fun t => (L (X t)).1) _
    have he (t : ℝ) : (L (X t)).1 = (L (1,0)).1*(X t).1 + (L (0,1)).1*(X t).2 := by
      rw [eq]; change (X t).1*_+(X t).2*_ = _; ring
    simp_rw [he]
    apply ((hX.1.scale (L (1,0)).1).add hs (hX.2.scale (L (0,1)).1)).mono
    calc
      _ ≤ ‖L‖*B+‖L‖*B := add_le_add (mul_le_mul_of_nonneg_right ((norm_fst_le _).trans h₁) hB)
        (mul_le_mul_of_nonneg_right ((norm_fst_le _).trans h₂) hB)
      _ = _ := by ring
  · change HasBound s (fun t => (L (X t)).2) _
    have he (t : ℝ) : (L (X t)).2 = (L (1,0)).2*(X t).1 + (L (0,1)).2*(X t).2 := by
      rw [eq]; change (X t).1*_+(X t).2*_ = _; ring
    simp_rw [he]
    apply ((hX.1.scale (L (1,0)).2).add hs (hX.2.scale (L (0,1)).2)).mono
    calc
      _ ≤ ‖L‖*B+‖L‖*B := add_le_add (mul_le_mul_of_nonneg_right ((norm_snd_le _).trans h₁) hB)
        (mul_le_mul_of_nonneg_right ((norm_snd_le _).trans h₂) hB)
      _ = _ := by ring

theorem invariant_family {α : ℝ} (hα : 0 < α) :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ ∀ η : ℝ, 0 < η →
      ∃ (r ξ : ℝ) (f : ℝ → Plane), 0 < r ∧ r < η ∧
        (∀ t, dynamics α (f t) = f (t+ξ)) ∧
        CurveBound s (fun t => f t-thetaEquiv.symm (circlePoint r t)) (C*r^2) := by
  obtain ⟨s,C,hs,hC,hfamily⟩ := weighted_invariant_curves hα
  let a := quadraticCoeff α
  have ha : 0 < a := by dsimp [a,quadraticCoeff]; positivity
  refine ⟨s,C*a,hs,mul_pos hC ha,?_⟩
  intro η hη
  obtain ⟨u,ξ,p,q,hu,hη',hp,hq,hpr,hqr,hinv,hclose⟩ := hfamily (a*η) (mul_pos ha hη)
  let f := fun x => a⁻¹ • planeFourierSeries p q x
  refine ⟨u/a,ξ,f, div_pos hu ha,(div_lt_iff₀ ha).mpr (by linarith),?_,?_⟩
  · intro t
    have hb := congrArg (fun y : Plane => a⁻¹ • y) (hinv t)
    simpa only [scaled, a, smul_smul, inv_mul_cancel₀ ha.ne',one_smul] using hb
  · obtain ⟨hl₁,hl₂⟩ := weightedFourierSummable_linearCircle thetaEquiv.symm s u
    obtain ⟨hr₁,hr₂⟩ := realFourierCoefficients_linearCircle thetaEquiv.symm u
    have hd := curve_bound_difference hs.le hp hq hl₁ hl₂ hpr hqr hr₁ hr₂ hclose
    simp_rw [planeFourierSeries_linearCircle] at hd
    have hcir (t : ℝ) : thetaEquiv.symm (circlePoint (u/a) t) = a⁻¹ • thetaEquiv.symm (circlePoint u t) := by
      rw [← map_smul]
      congr 1
      ext <;> simp [circlePoint,div_eq_mul_inv] <;> ring
    simp_rw [hcir, f,← smul_sub]
    rw [show C*a*(u/a)^2 = |a⁻¹| * (C*u^2) by
      rw [abs_of_pos (inv_pos.mpr ha)]; field_simp]
    exact scale_bound hd a⁻¹

private theorem ellipse_bound (s r : ℝ) (hr : 0 ≤ r) :
    CurveBound s (fun t => thetaEquiv.symm (circlePoint r t))
      ((2*‖thetaEquiv.symm.toContinuousLinearMap‖*Real.exp s)*r) := by
  obtain ⟨ha,hb⟩ := weightedFourierSummable_linearCircle thetaEquiv.symm s r
  obtain ⟨har,hbr⟩ := realFourierCoefficients_linearCircle thetaEquiv.symm r
  have hn := fourierNorm_linearCircle_le thetaEquiv.symm.toContinuousLinearMap s r
  rw [abs_of_nonneg hr] at hn
  simpa only [show planeFourierSeries (linearCircleFirstCoeff thetaEquiv.symm r)
    (linearCircleSecondCoeff thetaEquiv.symm r) = (fun t => thetaEquiv.symm (circlePoint r t)) from
    funext (planeFourierSeries_linearCircle thetaEquiv.symm.toContinuousLinearMap r)] using curve_bound_of_coeffs ha hb har hbr hn

private theorem derivative_control {s B : ℝ} {X : ℝ → Plane} (hs : 0 < s) (h : CurveBound s X B) (j : ℕ) (t : ℝ) :
    ‖iteratedDeriv j X t‖ ≤ fourierDerivativeBound j (s/2)*B := by
  obtain ⟨a,b,ha,hb,_,_,he,hn⟩ := curve_coeffs_of_bound h
  have h' := planeFourierSeries_iteratedDeriv_bound (s := s/2) (δ := s/2) (half_pos hs) (half_pos hs)
    (by rwa [add_halves] : WeightedFourierSummable (s/2+s/2) a)
    (by rwa [add_halves] : WeightedFourierSummable (s/2+s/2) b) j t
  rw [funext he,add_halves] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left hn (by dsimp [fourierDerivativeBound]; positivity))

structure NearCircle (f : ℝ → Plane) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : Function.Periodic f 1
  close : ∀ j ≤ 2, ∀ t, ‖iteratedDeriv j (fun x => f x-circlePoint 1 x) t‖ ≤ 1/100

/-- Rescale an analytic image by its actual derivative. A quadratic Fourier
remainder becomes a C² error proportional to r in the normalized curve. -/
theorem normalized_image_near_circle {G : Plane → Plane} (hG : AnalyticAt ℝ G 0)
    (h0 : G 0 = 0) (hlinear : HasFDerivAt G thetaEquiv.toContinuousLinearMap 0)
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ f : ℝ → Plane,
      CurveBound s (fun t => f t-thetaEquiv.symm (circlePoint r t)) (C*r^2) →
      NearCircle (fun t => r⁻¹ • G (f t)) := by
  let J := fun x => G x-thetaEquiv x
  have hJ : AnalyticAt ℝ J 0 := hG.sub (thetaEquiv.analyticAt _)
  have herr : J =O[𝓝 (0:Plane)] (fun x => ‖x‖^2) := by
    simpa only [J,h0,sub_zero,ContinuousLinearEquiv.coe_coe] using analytic_quadratic_remainder hG hlinear
  obtain ⟨M₁,r₁,hM₁,hr₁,hu⟩ := analytic_substitution_order ((fstL.analyticAt _).comp hJ)
    ((fstL.isBigO_comp J _).trans herr)
  obtain ⟨M₂,r₂,hM₂,hr₂,hv⟩ := analytic_substitution_order ((sndL.analyticAt _).comp hJ)
    ((sndL.isBigO_comp J _).trans herr)
  let B := C+2*‖thetaEquiv.symm.toContinuousLinearMap‖*Real.exp s
  let M := max M₁ M₂*B^2+2*‖thetaEquiv.toContinuousLinearMap‖*C
  let D := 1+fourierDerivativeBound 0 (s/2)+fourierDerivativeBound 1 (s/2)+fourierDerivativeBound 2 (s/2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hD₀ (j : ℕ) : 0 ≤ fourierDerivativeBound j (s/2) := by dsimp [fourierDerivativeBound]; positivity
  have hD : 0 < D := by dsimp [D]; linarith [hD₀ 0,hD₀ 1,hD₀ 2]
  refine ⟨min 1 (min (min r₁ r₂/B) (1/(100*(D*M)))),lt_min zero_lt_one (lt_min (div_pos (lt_min hr₁ hr₂) hB) (by positivity)),?_⟩
  intro r hr hr' f hdiff
  have hr1 : r ≤ 1 := (hr'.trans_le (min_le_left _ _)).le
  have hBr : B*r ≤ min r₁ r₂ := by
    have h := (lt_div_iff₀ hB).mp (hr'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hDr : D*M*r ≤ 1/100 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 100*(D*M))).mp
      (hr'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hf : CurveBound s f (B*r) := by
    have h := curve_bound_add hs.le hdiff (ellipse_bound s r hr.le)
    simp only [sub_add_cancel] at h
    apply h.mono
    dsimp [B]
    nlinarith [mul_nonneg (mul_nonneg hC.le hr.le) (sub_nonneg.mpr hr1)]
  have hrem : CurveBound s (fun t => J (f t)) (max M₁ M₂*(B*r)^2) := by
    refine ⟨(hu hs.le (by positivity) (hBr.trans (min_le_left _ _)) hf.1 hf.2).mono ?_,
      (hv hs.le (by positivity) (hBr.trans (min_le_right _ _)) hf.1 hf.2).mono ?_⟩
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
  have hsum := curve_bound_add hs.le hrem (linear_bound hs.le hdiff thetaEquiv.toContinuousLinearMap)
  have he (t : ℝ) : J (f t)+thetaEquiv (f t-thetaEquiv.symm (circlePoint r t)) = G (f t)-circlePoint r t := by
    simp [J,map_sub]
  simp only [ContinuousLinearEquiv.coe_coe,he] at hsum
  have hdiff' : CurveBound s (fun t => r⁻¹ • G (f t)-circlePoint 1 t) (M*r) := by
    have hscale (t : ℝ) : r⁻¹ • circlePoint r t = circlePoint 1 t := by
      ext <;> simp [circlePoint,hr.ne']
    have h := scale_bound hsum r⁻¹
    simp only [smul_sub,hscale,abs_of_pos (inv_pos.mpr hr)] at h
    convert h using 1
    dsimp [M]
    field_simp
  obtain ⟨a,b,ha,hb,_,_,he,_⟩ := curve_coeffs_of_bound hdiff'
  have hfun : (fun t => r⁻¹ • G (f t)) = fun t => planeFourierSeries a b t + circlePoint 1 t := by
    funext t; rw [he,sub_add_cancel]
  refine ⟨hfun ▸ ((planeFourierSeries_contDiff hs ha hb).add (circlePoint_smooth 1)),
    hfun ▸ (planeFourierSeries_periodic a b).add (circlePoint_periodic 1),?_⟩
  intro j hj t
  have hjD : fourierDerivativeBound j (s/2) ≤ D := by
    interval_cases j <;> dsimp [D] <;> linarith [hD₀ 0,hD₀ 1,hD₀ 2]
  exact (derivative_control hs hdiff' j t).trans ((mul_le_mul_of_nonneg_right hjD (by positivity)).trans (by linarith only [hDr]))

end HYM034.Weighted
