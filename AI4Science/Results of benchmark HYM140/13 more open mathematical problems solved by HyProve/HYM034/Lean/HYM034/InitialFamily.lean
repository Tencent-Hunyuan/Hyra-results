module

public import HYM034.InitialCurves
public import HYM034.Foundation.Proofs.EllipseStripGap

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.KAM

theorem tangent_gap {F : Plane → Plane} {s r ξ C N g : ℝ} {d : RationalCurveData}
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hd : Valid F d (s + 1) ξ)
    (hsize : max (fourierNorm (s + 1) d.a) (fourierNorm (s + 1) d.b) ≤ C * r)
    (hclose : max
      (fourierNorm s (fun k => d.va k - fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r) k))
      (fourierNorm s (fun k => d.vb k - fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r) k)) ≤ C * r^2)
    (hNd : fourierDerivativeBound 1 1 * C ≤ N)
    (hNl : fourierDerivativeBound 1 1 * (2 * ‖thetaEquiv.symm.toContinuousLinearMap‖ * Real.exp (s+1)) ≤ N)
    (hgap : g*r^2 ≤ ellipseTangentMean r -
      fourierNorm s (tangentSquareRemainder (ellipseTangentMean r)
        (fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r))
        (fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r))))
    (hsmall : 8*N*C*r ≤ g) :
    max (fourierNorm s d.va) (fourierNorm s d.vb) ≤ N*r ∧
      (g/2)*r^2 ≤ ellipseTangentMean r -
        fourierNorm s (tangentSquareRemainder (ellipseTangentMean r) d.va d.vb) := by
  have hD : 0 ≤ fourierDerivativeBound 1 1 := by dsimp [fourierDerivativeBound]; positivity
  obtain ⟨hda, hdb⟩ := hd.derivative_coeff hs
  have hdata : max (fourierNorm s d.va) (fourierNorm s d.vb) ≤ N*r := by
    rw [hda, hdb]
    exact (fourier_derivative_norm_max (by norm_num : (0 : ℝ) < 1) hd.ha hd.hb 1).trans
      ((mul_le_mul_of_nonneg_left hsize hD).trans (by nlinarith [mul_le_mul_of_nonneg_right hNd hr]))
  obtain ⟨hla, hlb⟩ := weightedFourierSummable_linearCircle thetaEquiv.symm (s+1) r
  have hla' := weightedFourierSummable_derivative 1 (by norm_num : (0 : ℝ) < 1) hla
  have hlb' := weightedFourierSummable_derivative 1 (by norm_num : (0 : ℝ) < 1) hlb
  have hlin : max
      (fourierNorm s (fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r)))
      (fourierNorm s (fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r))) ≤ N*r := by
    have hh := fourierNorm_linearCircle_le thetaEquiv.symm.toContinuousLinearMap (s+1) r
    rw [abs_of_nonneg hr] at hh
    exact (fourier_derivative_norm_max (by norm_num : (0 : ℝ) < 1) hla hlb 1).trans
      ((mul_le_mul_of_nonneg_left hh hD).trans (by nlinarith [mul_le_mul_of_nonneg_right hNl hr]))
  have hds := hd.mono (show s ≤ s+1 by linarith)
  have hdiff := tangentSquare_difference_bound (c := ellipseTangentMean r) hs
    (mul_nonneg hN hr) (mul_nonneg hC (sq_nonneg r)) hla' hlb' hds.hva hds.hvb
    ((le_max_left _ _).trans hlin) ((le_max_right _ _).trans hlin)
    ((le_max_left _ _).trans hdata) ((le_max_right _ _).trans hdata)
    ((le_max_left _ _).trans hclose) ((le_max_right _ _).trans hclose)
  have hf := weightedFourierSummable_tangentSquareRemainder hs hla' hlb' (ellipseTangentMean r)
  have hg := weightedFourierSummable_tangentSquareRemainder hs hds.hva hds.hvb (ellipseTangentMean r)
  have ht := fourierNorm_add hf (weightedFourierSummable_sub hg hf)
  have heq : (fun k =>
      tangentSquareRemainder (ellipseTangentMean r)
        (fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r))
        (fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r)) k +
      (tangentSquareRemainder (ellipseTangentMean r) d.va d.vb k -
       tangentSquareRemainder (ellipseTangentMean r)
        (fourierDerivativeCoeff 1 (linearCircleFirstCoeff thetaEquiv.symm r))
        (fourierDerivativeCoeff 1 (linearCircleSecondCoeff thetaEquiv.symm r)) k)) =
      tangentSquareRemainder (ellipseTangentMean r) d.va d.vb := by
    funext k
    ring
  rw [heq] at ht
  exact ⟨hdata, by nlinarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)]⟩


theorem initial_frame {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∃ (s g : ℝ) (p : Polynomial ℝ) (χ : Plane → Plane) (C δ N : ℝ),
      0 < s ∧ 0 < g ∧ 0 < C ∧ 0 < δ ∧ 0 < N ∧
      polynomialAngle p 0 = 0 ∧ deriv (polynomialAngle p) 0 = HYM034.twist α/(Weighted.quadraticCoeff α)^2 ∧
      AnalyticAt ℝ χ 0 ∧ χ 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z) ∧
      ((fun z => χ z - thetaEquiv.symm z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) ∧
      ((fun z => Weighted.scaled α (χ z) - χ (rotationNormalForm (polynomialAngle p) z))
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (m+4))) ∧
      ∀ r ξ : ℝ, 0 < r → r < δ →
        actionFrequency p (r ^ 2 / 2) = 2 * Real.pi * ξ →
        ∃ d : RationalCurveData, Valid (Weighted.scaled α) d (s + 1) ξ ∧
          (∀ x, d.curve x = χ (circlePoint r x)) ∧
          max (fourierNorm (s + 1) d.a) (fourierNorm (s + 1) d.b) ≤ C * r ∧
          d.errorSize (s + 1) ≤ C * r ^ (m + 4) ∧
          max (fourierNorm (s + 1) (fun k => d.a k - linearCircleFirstCoeff thetaEquiv.symm r k))
            (fourierNorm (s + 1) (fun k => d.b k - linearCircleSecondCoeff thetaEquiv.symm r k)) ≤ C * r ^ 2 ∧
          max (fourierNorm s d.va) (fourierNorm s d.vb) ≤ N * r ∧
          g * r ^ 2 ≤ ellipseTangentMean r -
            fourierNorm s (tangentSquareRemainder (ellipseTangentMean r) d.va d.vb) ∧
          (∀ x, planeFourierSeries d.va d.vb x ≠ 0) := by
  obtain ⟨s, g, hs, hg, hgap⟩ := ellipse_strip_gap
  obtain ⟨p, χ, C, δ, hp, hpd, hχ, hχ0, hω, hχj, herror, hC, hδ, hd⟩ :=
    initial_curves hα m hs.le
  let B := fourierDerivativeBound 1 1
  let N := max (B * C)
    (B * (2 * ‖thetaEquiv.symm.toContinuousLinearMap‖ * Real.exp (s+1))) + 1
  have hB : 0 < B := by dsimp [B,fourierDerivativeBound]; positivity
  have hN : 0 < N := by
    dsimp [N]
    have h := le_max_left (B*C) (B*(2*‖thetaEquiv.symm.toContinuousLinearMap‖*Real.exp (s+1)))
    linarith [mul_pos hB hC]
  have hNd : B*C ≤ N := (le_max_left _ _).trans (by dsimp [N]; linarith)
  have hNl : B*(2*‖thetaEquiv.symm.toContinuousLinearMap‖*Real.exp (s+1)) ≤ N :=
    (le_max_right _ _).trans (by dsimp [N]; linarith)
  have hden : 0 < 8*N*C := by positivity
  refine ⟨s, g/2, p, χ, C, min δ (g/(8*N*C)), N,
    hs, half_pos hg, hC, lt_min hδ (div_pos hg hden), hN, hp, hpd, hχ, hχ0, hω, hχj, herror, ?_⟩
  intro r ξ hr hrδ hξ
  have hrδ₁ : |r| < δ := by
    rw [abs_of_pos hr]
    exact lt_of_lt_of_le hrδ (min_le_left _ _)
  obtain ⟨d, hv, he, hn, herr, hcl, htcl⟩ := hd r ξ hrδ₁ hξ
  rw [abs_of_pos hr] at hn herr hcl htcl
  have hsmall : 8*N*C*r ≤ g := by
    have h := lt_of_lt_of_le hrδ (min_le_right δ (g/(8*N*C)))
    have h' := (lt_div_iff₀ hden).mp h
    nlinarith
  obtain ⟨hV, hG⟩ := tangent_gap hs.le hr.le hC.le hN.le hv hn htcl
    hNd hNl (hgap r) hsmall
  have hpositive : 0 < ellipseTangentMean r := by
    dsimp [ellipseTangentMean]
    exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
      (sq_pos_of_pos hr)) (sq_pos_of_pos gamma_pos)
  have hsafe : fourierNorm s (tangentSquareRemainder (ellipseTangentMean r) d.va d.vb) <
      ellipseTangentMean r := by
    have hgr : 0 < (g/2)*r^2 := mul_pos (half_pos hg) (sq_pos_of_pos hr)
    linarith
  have hvs := hv.mono (show s ≤ s+1 by linarith)
  have hnonzero := (tangentSquareInverse_properties hs.le hpositive hvs.hva hvs.hvb
    hv.hvar hv.hvbr hsafe).2.2.2.2
  exact ⟨d, hv, he, hn, herr, hcl, hV, hG, hnonzero⟩


theorem diophantine_family {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∃ (s g C N D : ℝ) (p : Polynomial ℝ) (χ : Plane → Plane)
      (r ξ : ℕ → ℝ) (d : ℕ → RationalCurveData),
      0 < s ∧ 0 < g ∧ 0 < C ∧ 0 < N ∧ 0 < D ∧
      polynomialAngle p 0 = 0 ∧ deriv (polynomialAngle p) 0 = HYM034.twist α/(Weighted.quadraticCoeff α)^2 ∧
      AnalyticAt ℝ χ 0 ∧ χ 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z) ∧
      ((fun z => χ z - thetaEquiv.symm z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) ∧
      ((fun z => Weighted.scaled α (χ z) - χ (rotationNormalForm (polynomialAngle p) z))
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (m+4))) ∧
      Tendsto r atTop (𝓝 0) ∧ ∀ n,
        0 < r n ∧ actionFrequency p ((r n)^2 / 2) = 2 * Real.pi * ξ n ∧
        DiophantineLowerBound (ξ n) (D*(r n)^2) 2 ∧
        Valid (Weighted.scaled α) (d n) (s+1) (ξ n) ∧
        (∀ x, (d n).curve x = χ (circlePoint (r n) x)) ∧
        max (fourierNorm (s+1) (d n).a) (fourierNorm (s+1) (d n).b) ≤ C*r n ∧
        (d n).errorSize (s+1) ≤ C*(r n)^(m+4) ∧
        max (fourierNorm (s+1) (fun k => (d n).a k - linearCircleFirstCoeff thetaEquiv.symm (r n) k))
          (fourierNorm (s+1) (fun k => (d n).b k - linearCircleSecondCoeff thetaEquiv.symm (r n) k)) ≤
            C*(r n)^2 ∧
        max (fourierNorm s (d n).va) (fourierNorm s (d n).vb) ≤ N*r n ∧
        g*(r n)^2 ≤ ellipseTangentMean (r n) -
          fourierNorm s (tangentSquareRemainder (ellipseTangentMean (r n)) (d n).va (d n).vb) ∧
        (∀ x, planeFourierSeries (d n).va (d n).vb x ≠ 0) := by
  classical
  obtain ⟨s,g,p,χ,C,δ,N,hs,hg,hC,hδ,hN,hp,ht,ha,h0,hω,hjet,herror,hfamily⟩ := initial_frame hα m
  have hpos : 0 < deriv (polynomialAngle p) 0 := by
    rw [ht]
    exact div_pos (HYM034.twist_pos hα) (sq_pos_of_pos (by unfold Weighted.quadraticCoeff; positivity))
  obtain ⟨D,r₀,ξ₀,hD,hr,hnear⟩ := Weighted.nearby_radii hp hpos
  have hrpos (n : ℕ) := (hnear n).1
  have hfreq (n : ℕ) := (hnear n).2.1
  have hsmall : ∀ᶠ n in atTop, r₀ n < δ := hr.eventually (gt_mem_nhds hδ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hsmall
  have he (n : ℕ) := hfamily (r₀ (n+M)) (ξ₀ (n+M)) (hrpos _)
    (hM _ (by omega)) (hfreq _)
  choose d hd using he
  refine ⟨s,g,C,N,D,p,χ,(fun n => r₀ (n+M)),(fun n => ξ₀ (n+M)),d,
    hs,hg,hC,hN,hD,hp,ht,ha,h0,hω,hjet,herror,hr.comp (tendsto_add_atTop_nat M),?_⟩
  intro n
  exact ⟨hrpos _,hfreq _,(hnear (n+M)).2.2,hd n⟩

end HYM034.KAM
