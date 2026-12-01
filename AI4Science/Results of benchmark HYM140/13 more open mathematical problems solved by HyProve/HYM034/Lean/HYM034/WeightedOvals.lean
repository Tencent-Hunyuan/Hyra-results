module

public import HYM034.InitialCoefficient
public import HYM034.InitialFamily
public import HYM034.InvariantCurve
public import HYM034.SmallRadii

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.KAM

/-- Invariant, analytic, arbitrarily small ovals for every positive exponent.
The quadratic Fourier bound gives uniform control of their normalized curvature. -/
theorem weighted_invariant_curves {α : ℝ} (hα : 0 < α) :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ ∀ η : ℝ, 0 < η →
      ∃ (r ξ : ℝ) (a b : ℤ → ℂ),
        0 < r ∧ r < η ∧
        WeightedFourierSummable s a ∧ WeightedFourierSummable s b ∧
        RealFourierCoefficients a ∧ RealFourierCoefficients b ∧
        (∀ x, Weighted.scaled α (planeFourierSeries a b x) = planeFourierSeries a b (x+ξ)) ∧
        max (fourierNorm s (fun k => a k-linearCircleFirstCoeff thetaEquiv.symm r k))
          (fourierNorm s (fun k => b k-linearCircleSecondCoeff thetaEquiv.symm r k)) ≤ C*r^2 := by
  obtain ⟨R,M,model⟩ := exists_map_bounds (Weighted.analyticAt_scaled α) (Weighted.area_scaled hα)
  obtain ⟨s,g,C,N₀,D,p,χ,r,ξ,d,hs,hg,hC,hN₀,hD,hp,ht,ha,h0,hω,hjet,herr,hr,hdata⟩ :=
    diophantine_family hα 40
  have hdef : germDefect (Weighted.scaled α) p χ =O[𝓝 (0:Plane)] (fun z => ‖z‖^(40+4)) := herr
  have hpos : 0 < deriv (polynomialAngle p) 0 := by
    rw [ht]
    exact div_pos (HYM034.twist_pos hα) (sq_pos_of_pos (by unfold Weighted.quadraticCoeff; positivity))
  obtain ⟨δ₀,hδ₀,hmean⟩ := initial_mean (Weighted.analyticAt_scaled α) hpos ha h0 hω hdef
  let τ : ℝ := deriv (polynomialAngle p) 0/(16*Real.pi^2)
  have hτ : 0 < τ := div_pos hpos (by positivity)
  have hrp (n : ℕ) : 0 < r n := (hdata n).1
  have hnum := radius_conditions (D:=D) (δ:=s/12) (C:=C) (N₀:=N₀) hr hrp (M := M) (half_pos hg) hτ model.hr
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
  rcases hn with ⟨hdom,hvN,hG,hγ₁,hch,hquad,hsize,hstep,hEb,hHb⟩
  let γ := (g/2)*(r n)^2
  let N := 1+M
  let L := radiusShear N (g/2) (r n)
  have hγ : 0 < γ := mul_pos (half_pos hg) (sq_pos_of_pos hrn)
  have hN : 0 < N := by dsimp [N]; linarith [model.hM]
  have hmean' := hmean (r n) (ξ n) s hrn hrδ hfreq (d n) hdS he
  have htw : 2*τ ≤ ‖shearCoeff (Weighted.scaled α) (ξ n) (d n).a (d n).b (d n).va (d n).vb 0‖ := by
    rw [show 2*τ = deriv (polynomialAngle p) 0/(8*Real.pi^2) by dsimp [τ]; ring]
    exact hmean'
  have hgap' : γ + 4*1*(r n)^10 ≤ c - fourierNorm s (tangentSquareRemainder c (d n).va (d n).vb) := by
    have hh := mul_le_mul_of_nonneg_right hG (sq_nonneg (r n))
    dsimp only [c,γ]
    linarith only [hgap,hh]
  have hupper : 4*M*(1*(1+γ⁻¹))^2 ≤ L := by
    simpa only [one_mul] using radius_shear_majorant model.hM (half_pos hg) hrn hγ₁
  have hmargin := reference_stable model hc hγ (N := 1) (τ := τ) zero_le_one hpow hpow hdS
    ((add_le_add hnormS (le_refl _)).trans hdom) ((add_le_add htan (le_refl _)).trans hvN)
    hgap' hupper ((add_le_add (le_refl τ) hch).trans
      (show τ+τ ≤ ‖shearCoeff (Weighted.scaled α) (ξ n) (d n).a (d n).b (d n).va (d n).vb 0‖ by
        simpa only [two_mul] using htw))
  have hstrip : newtonStrip (s/2) (s/12) 0 = s := by norm_num [newtonStrip]; ring
  let A := (1+M)*kamErrorBound (D*(r n)^2) (s/12) 2 (N*(1+γ⁻¹)) L τ+1
  have hL : 0 ≤ L := by dsimp [L,radiusShear]; positivity
  have hA : 0 < A := by
    have hM := model.hM
    dsimp [A,kamErrorBound,kamCorrectionBound,solverOperatorBound,cohomologyBound,fourierDerivativeBound]
    positivity
  have hDS : Valid (Weighted.scaled α) (d n) (newtonStrip (s/2) (s/12) 0) (ξ n) := by rwa [hstrip]
  have hMS : Stable (Weighted.scaled α) R (d n) (newtonStrip (s/2) (s/12) 0) (ξ n) c
      (N*(1+γ⁻¹)) ((r n)^10) ((r n)^10) L τ := by
    rw [hstrip]
    intro t htp hts e he du dv
    have h := hmargin t htp hts e he du dv
    refine ⟨h.domain,h.den,h.frame.trans ?_,h.shear,h.mean⟩
    exact mul_le_mul_of_nonneg_right (by dsimp [N]; linarith [model.hM]) (by positivity)
  have hES : (d n).errorSize (newtonStrip (s/2) (s/12) 0) ≤ C*(r n)^44 := by rwa [hstrip]
  obtain ⟨a,b,ha',hb',har,hbr,hinv,hclose,hderiv⟩ :=
    invariant_curve_near_approximation model (mul_pos hD (sq_pos_of_pos hrn)) hdio
      (half_pos hs) (by positivity : 0 < s/12) hc (mul_pos (half_pos hg) (sq_pos_of_pos hrn))
      hN.le hL hτ (by positivity : 0≤C*(r n)^44) hA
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

end HYM034.KAM
