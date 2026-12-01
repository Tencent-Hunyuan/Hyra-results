module

public import HYM034.Foundation.Proofs.DiophantineInitialCurves
public import HYM034.Foundation.Proofs.ActualFourierMeanTwist
public import HYM034.Foundation.Proofs.InitialRadiusMargins

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- The actual map has arbitrarily small invariant analytic curves. Their
Fourier distance from the fixed linear ellipse is quadratic in the radius.
No smallness, twist, or arithmetic hypothesis remains in this statement. -/
theorem actual_invariant_curves :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ ∀ η : ℝ, 0 < η →
      ∃ (r ξ : ℝ) (a b : ℤ → ℂ),
        0 < r ∧ r < η ∧
        WeightedFourierSummable s a ∧ WeightedFourierSummable s b ∧
        RealFourierCoefficients a ∧ RealFourierCoefficients b ∧
        (∀ x, localT (planeFourierSeries a b x) = planeFourierSeries a b (x+ξ)) ∧
        max (fourierNorm s (fun k => a k-linearCircleFirstCoeff thetaEquiv.symm r k))
          (fourierNorm s (fun k => b k-linearCircleSecondCoeff thetaEquiv.symm r k)) ≤ C*r^2 := by
  obtain ⟨s,g,C,N₀,p,χ,r,ξ,d,hs,hg,hC,hN₀,hp,ht,ha,h0,hω,hjet,herr,hr,hdata⟩ :=
    diophantine_initial_curves 40
  have hdef : chartDefect p χ =O[𝓝 (0:Plane)] (fun z => ‖z‖^(40+4)) := herr
  obtain ⟨δ₀,hδ₀,hmean⟩ := actual_fourier_mean_twist ht ha h0 hω hdef
  let D : ℝ := 81/(1400*Real.pi)
  let τ : ℝ := 81/(560*Real.pi^2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hrp (n : ℕ) : 0 < r n := (hdata n).1
  have hnum := radius_smallness (D:=D) (δ:=s/12) (N:=1) (g:=g/2) (τ:=τ)
    (C:=C) (N₀:=N₀) hr hrp hD (by positivity) (by norm_num) (half_pos hg) hτ hC
  refine ⟨s/2,C+1,half_pos hs,by linarith,?_⟩
  intro η hη
  have hsmall : ∀ᶠ n in atTop, r n < min δ₀ (min η 1) :=
    hr.eventually (gt_mem_nhds (lt_min hδ₀ (lt_min hη (by norm_num))))
  obtain ⟨n,hn,hsmall⟩ := (hnum.and hsmall).exists
  rcases hdata n with ⟨hrn,hfreq,hdio,hd,he,hnorm,herror,hlin,htan,hgap,hnonzero⟩
  have hrδ : r n < δ₀ := hsmall.trans_le (min_le_left _ _)
  have hrη : r n < η := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr1 : r n ≤ 1 := (hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hdS := hd.mono (show s ≤ s+1 by linarith)
  have hnormS : max (fourierNorm s (d n).a) (fourierNorm s (d n).b) ≤ C*r n :=
    (max_le_max (fourierNorm_mono (by linarith : s ≤ s+1) hd.ha)
      (fourierNorm_mono (by linarith : s ≤ s+1) hd.hb)).trans hnorm
  have herrorS : (d n).errorSize s ≤ C*(r n)^44 :=
    (max_le_max (fourierNorm_mono (by linarith : s ≤ s+1) hd.hea)
      (fourierNorm_mono (by linarith : s ≤ s+1) hd.heb)).trans herror
  let c := ellipseTangentMean (r n)
  have hc : 0 < c := by
    have hgR := mul_pos hg (sq_pos_of_pos hrn)
    have hz := fourierNorm_nonneg s (tangentSquareRemainder c (d n).va (d n).vb)
    dsimp only [c] at *
    linarith
  have hpow : 0 ≤ (r n)^10 := pow_nonneg hrn.le _
  dsimp only at hn
  rcases hn with ⟨hW,hQ,hN,hG,hS,hT,hquad,hsize,hstep,hEb,hHb⟩
  have hsmallW : 2*(C*r n) ≤ 1/2 := by linarith
  obtain ⟨hw,hq⟩ := initial_denominator_bounds hs.le hdS.ha hdS.hb hdS.har hdS.hbr hnormS hsmallW
  have hw' : fourierNorm s (localWFourier (d n).a (d n).b) ≤ 1/2 := by linarith
  have hq' : fourierNorm s (localQFourier (d n).a (d n).b) ≤ 1/2 := by linarith
  have hgR : 0 < g*(r n)^2 := mul_pos hg (sq_pos_of_pos hrn)
  have hden : fourierNorm s (tangentSquareRemainder c (d n).va (d n).vb) < c := by
    dsimp only [c]; linarith
  have hmean' : 2*τ ≤ ‖rationalCurveShearCoeff (ξ n) c (d n).a (d n).b (d n).va (d n).vb 0‖ := by
    have hm := hmean (r n) (ξ n) s c hrn hrδ hs hc hfreq (d n) hdS he hw' hq' hden
    have heq : 2*τ = 81/(280*Real.pi^2) := by dsimp [τ]; ring
    rw [heq]
    exact hm
  have hgap' : 2*(g/2)*(r n)^2 ≤ c-fourierNorm s (tangentSquareRemainder c (d n).va (d n).vb) := by
    dsimp only [c]; linarith
  have hm := initial_radius_margins hs.le hc (half_pos hg) hrn hdS hnormS htan hgap'
    hmean' hW hQ hN hG hS hT
  have hstrip : newtonStrip (s/2) (s/12) 0 = s := by norm_num [newtonStrip]; ring
  let A := kamErrorBound (D*(r n)^2) (s/12) 2 (1*(1+((g/2)*(r n)^2)⁻¹))
    (radiusShear 1 (g/2) (r n)) τ+1
  have hL : 0 ≤ radiusShear 1 (g/2) (r n) := by dsimp [radiusShear]; positivity
  have hA : 0 < A := by
    dsimp [A,kamErrorBound,kamCorrectionBound,solverOperatorBound,cohomologyBound,fourierDerivativeBound]
    positivity
  have hDS : (d n).Valid (newtonStrip (s/2) (s/12) 0) (ξ n) := by rwa [hstrip]
  have hMS : (d n).Margins (newtonStrip (s/2) (s/12) 0) (ξ n) c
      ((g/2)*(r n)^2) 1 ((r n)^10) ((r n)^10) (radiusShear 1 (g/2) (r n)) τ := by rwa [hstrip]
  have hES : (d n).errorSize (newtonStrip (s/2) (s/12) 0) ≤ C*(r n)^44 := by rwa [hstrip]
  obtain ⟨a,b,ha',hb',har,hbr,hinv,hclose,hderiv⟩ :=
    rational_invariant_curve_near_approximation (mul_pos hD (sq_pos_of_pos hrn)) hdio
      (half_pos hs) (by positivity : 0 < s/12) hc (mul_pos (half_pos hg) (sq_pos_of_pos hrn))
      (by norm_num : (0:ℝ)≤1) hpow hpow hL hτ (by positivity : 0≤C*(r n)^44) hA
      (by dsimp [A]; linarith) hquad hsize hstep hEb hHb hDS hMS hES
  have hclose' := hclose.trans hEb
  have hρ : s/2 ≤ s+1 := by linarith
  have hbase := hd.mono hρ
  have hlc := weightedFourierSummable_linearCircle thetaEquiv.symm (s/2) (r n)
  have hlin' : max
      (fourierNorm (s/2) (fun k => (d n).a k-linearCircleFirstCoeff thetaEquiv.symm (r n) k))
      (fourierNorm (s/2) (fun k => (d n).b k-linearCircleSecondCoeff thetaEquiv.symm (r n) k)) ≤ C*(r n)^2 :=
    (max_le_max (fourierNorm_mono hρ (weightedFourierSummable_sub hd.ha
      (weightedFourierSummable_linearCircle thetaEquiv.symm (s+1) (r n)).1))
      (fourierNorm_mono hρ (weightedFourierSummable_sub hd.hb
      (weightedFourierSummable_linearCircle thetaEquiv.symm (s+1) (r n)).2))).trans hlin
  have htriangle := fourier_maxNorm_sub_triangle ha' hb' hbase.ha hbase.hb hlc.1 hlc.2
  refine ⟨r n,ξ n,a,b,hrn,hrη,ha',hb',har,hbr,hinv,?_⟩
  have hpowle : (r n)^10 ≤ (r n)^2 := pow_le_pow_of_le_one hrn.le hr1 (by omega)
  linarith

end HYM034.Foundation.Construction
