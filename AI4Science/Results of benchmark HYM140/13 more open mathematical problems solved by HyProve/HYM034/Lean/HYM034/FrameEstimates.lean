module

public import HYM034.CurveData
public import HYM034.MapEstimates

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open HYM034.Foundation HYM034.Foundation.Construction HYM034.Fourier
namespace HYM034.KAM

theorem curve_bound_of_coeffs {s B : ℝ} {a b : ℤ → ℂ}
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hn : max (fourierNorm s a) (fourierNorm s b) ≤ B) : CurveBound s (planeFourierSeries a b) B :=
  ⟨⟨a,ha,har,fun _ => rfl,(le_max_left _ _).trans hn⟩,
   ⟨b,hb,hbr,fun _ => rfl,(le_max_right _ _).trans hn⟩⟩

theorem curve_coeffs_of_bound {s B : ℝ} {X : ℝ → Plane} (h : CurveBound s X B) :
    ∃ a b : ℤ → ℂ, WeightedFourierSummable s a ∧ WeightedFourierSummable s b ∧
      RealFourierCoefficients a ∧ RealFourierCoefficients b ∧
      (∀ x, planeFourierSeries a b x = X x) ∧ max (fourierNorm s a) (fourierNorm s b) ≤ B := by
  obtain ⟨a,ha,har,hav,han⟩ := h.1
  obtain ⟨b,hb,hbr,hbv,hbn⟩ := h.2
  exact ⟨a,b,ha,hb,har,hbr,fun x => Prod.ext (hav x) (hbv x),max_le han hbn⟩

theorem curve_bound_translate {s B : ℝ} {X : ℝ → Plane} (h : CurveBound s X B) (ξ : ℝ) :
    CurveBound s (fun x => X (x+ξ)) B := by
  obtain ⟨a,b,ha,hb,har,hbr,hv,hn⟩ := curve_coeffs_of_bound h
  have he := curve_bound_of_coeffs (weightedFourierSummable_translate ha ξ)
    (weightedFourierSummable_translate hb ξ) (realFourierCoefficients_translate har _)
    (realFourierCoefficients_translate hbr _) (by simpa only [fourierNorm_translate] using hn)
  simpa only [show planeFourierSeries (translateFourierCoeff ξ a) (translateFourierCoeff ξ b) =
    (fun x => X (x+ξ)) from funext (fun x => (planeFourierSeries_translate _ _ _ x).trans (hv _))] using he

theorem curve_bound_add {s A B : ℝ} {X Y : ℝ → Plane} (hs : 0 ≤ s)
    (h : CurveBound s X A) (g : CurveBound s Y B) : CurveBound s (fun x => X x+Y x) (A+B) :=
  ⟨h.1.add hs g.1,h.2.add hs g.2⟩

theorem curve_bound_difference {s D : ℝ} {a b u v : ℤ → ℂ} (hs : 0 ≤ s)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hur : RealFourierCoefficients u) (hvr : RealFourierCoefficients v)
    (hn : max (fourierNorm s (fun k => a k-u k)) (fourierNorm s (fun k => b k-v k)) ≤ D) :
    CurveBound s (fun x => planeFourierSeries a b x-planeFourierSeries u v x) D := by
  have h := curve_bound_of_coeffs (weightedFourierSummable_sub ha hu) (weightedFourierSummable_sub hb hv)
    (realFourierCoefficients_sub har hur) (realFourierCoefficients_sub hbr hvr) hn
  simpa only [show planeFourierSeries (fun k => a k-u k) (fun k => b k-v k) =
    (fun x => planeFourierSeries a b x-planeFourierSeries u v x) from funext (planeFourierSeries_sub hs ha hb hu hv)] using h

theorem moving_normal_bound {s c G : ℝ} {a b : ℤ → ℂ} (hs : 0 ≤ s) (hc : 0 < c)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hden : fourierNorm s (tangentSquareRemainder c a b) < c) (hG : analyticFrameBound s c a b ≤ G) :
    CurveBound s (fun x => normalCompanion (planeFourierSeries a b x)) G := by
  obtain ⟨hna,hnb,hnar,hnbr,haN,hbN,he⟩ := normalCoeff_properties hs hc ha hb har hbr hden
  let d := (c - fourierNorm s (tangentSquareRemainder c a b))⁻¹
  have hmax : 0 ≤ max (fourierNorm s a) (fourierNorm s b) :=
    (fourierNorm_nonneg _ _).trans (le_max_left _ _)
  have hd : 0 ≤ d := inv_nonneg.mpr (sub_pos.mpr hden).le
  have hn : max (fourierNorm s a) (fourierNorm s b) * d ≤ G :=
    (mul_le_mul_of_nonneg_left (by linarith : d ≤ 1+d) hmax).trans hG
  have hh := curve_bound_of_coeffs hna hnb hnar hnbr (max_le
    (haN.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hd).trans hn))
    (hbN.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hd).trans hn)))
  simpa only [funext he] using hh

theorem area_bound {s B C : ℝ} {X Y : ℝ → Plane} (hs : 0 ≤ s)
    (h : CurveBound s X B) (g : CurveBound s Y C) : HasBound s (fun x => areaForm (X x) (Y x)) (2*B*C) := by
  rw [show 2*B*C = B*C+B*C by ring]
  exact (h.1.mul hs g.2).sub hs (h.2.mul hs g.1)

theorem reducedShear_eq (L : Plane →L[ℝ] Plane) (v w : Plane) :
    reducedShear L v w = areaForm (L (normalCompanion v)) (normalCompanion w) := by
  simp [reducedShear,reducedDerivative,frameCoordinates,tangentFrame,fstL,sndL,areaForm,mul_comm]

def shearValue (F : Plane → Plane) (ξ : ℝ) (X V : ℝ → Plane) (t : ℝ) :=
  reducedShear (fderiv ℝ F (X t)) (V t) (V (t+ξ))

theorem shear_bound {F : Plane → Plane} {s r M G ξ : ℝ} {X V : ℝ → Plane}
    (hm : MapBounds F r M) (hs : 0 ≤ s) (hX : CurveBound s X r)
    (hn : CurveBound s (fun x => normalCompanion (V x)) G) :
    HasBound s (shearValue F ξ X V) (4*M*G^2) := by
  have h := area_bound hs (hm.linear hs hX hn) (curve_bound_translate hn ξ)
  convert h using 1
  · funext x; exact reducedShear_eq _ _ _
  · ring

theorem shear_change {F : Plane → Plane} {s r M G E H ξ : ℝ} {X Y U V : ℝ → Plane}
    (hm : MapBounds F r M) (hs : 0 < s) (hX : CurveBound s X r) (hY : CurveBound s Y r)
    (hE : CurveBound s (fun t => Y t-X t) E)
    (hU : CurveBound s (fun t => normalCompanion (U t)) G)
    (hV : CurveBound s (fun t => normalCompanion (V t)) G)
    (hH : CurveBound s (fun t => normalCompanion (V t)-normalCompanion (U t)) H) :
    HasBound s (fun t => shearValue F ξ Y V t-shearValue F ξ X U t) (8*M*G*H+8*M*E*G^2) := by
  have hd := curve_bound_add hs.le (hm.linear hs.le hY hH) (hm.linear_difference hs hX hY hE hU)
  have a := area_bound hs.le hd (curve_bound_translate hV ξ)
  have b := area_bound hs.le (hm.linear hs.le hX hU) (curve_bound_translate hH ξ)
  convert a.add hs.le b using 1
  · funext t
    simp [shearValue,reducedShear_eq,areaForm,map_sub]
    ring
  · ring

end HYM034.KAM
