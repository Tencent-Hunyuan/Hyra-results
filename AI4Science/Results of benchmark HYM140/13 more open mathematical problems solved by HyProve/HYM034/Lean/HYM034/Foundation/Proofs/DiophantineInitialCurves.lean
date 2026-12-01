module

public import HYM034.Foundation.Proofs.ActualInitialFrame
public import HYM034.Foundation.Proofs.QuadraticActionSequence

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Arbitrarily high-order approximate invariant curves with verified
Diophantine frequencies and analytic tangent inverses. The Diophantine
constant degenerates quadratically in the radius; it is not uniform. -/
theorem diophantine_initial_curves (m : ℕ) :
    ∃ (s g C N : ℝ) (p : Polynomial ℝ) (χ : Plane → Plane)
      (r ξ : ℕ → ℝ) (d : ℕ → RationalCurveData),
      0 < s ∧ 0 < g ∧ 0 < C ∧ 0 < N ∧
      polynomialAngle p 0 = 0 ∧ deriv (polynomialAngle p) 0 = 81 / 35 ∧
      AnalyticAt ℝ χ 0 ∧ χ 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm χ z) ∧
      ((fun z => χ z - thetaEquiv.symm z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) ∧
      ((fun z => localT (χ z) - χ (rotationNormalForm (polynomialAngle p) z))
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (m+4))) ∧
      Tendsto r atTop (𝓝 0) ∧ ∀ n,
        0 < r n ∧ actionFrequency p ((r n)^2 / 2) = 2 * Real.pi * ξ n ∧
        DiophantineLowerBound (ξ n) ((81/(1400*Real.pi))*(r n)^2) 2 ∧
        (d n).Valid (s+1) (ξ n) ∧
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
  obtain ⟨s,g,p,χ,C,δ,N,hs,hg,hC,hδ,hN,hp,ht,ha,h0,hω,hjet,herror,hfamily⟩ := actual_initial_frame m
  obtain ⟨N₀,J,hJ,hJdata⟩ := quadratic_action_sequence hp ht
  let r₀ : ℕ → ℝ := fun n => Real.sqrt (2*J n)
  let ξ₀ : ℕ → ℝ := fun n => quadraticNearby rotationNumber (n+N₀+1)
  have hrpos (n : ℕ) : 0 < r₀ n := Real.sqrt_pos.mpr (mul_pos (by norm_num) (hJdata n).1)
  have hr2 (n : ℕ) : (r₀ n)^2 = 2*J n := Real.sq_sqrt (by nlinarith [(hJdata n).1])
  have hr : Tendsto r₀ atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp (hJ.const_mul 2)
    simpa [r₀, Function.comp_def] using h
  have hfreq (n : ℕ) : actionFrequency p ((r₀ n)^2/2) = 2*Real.pi*ξ₀ n := by
    rw [hr2]
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using (hJdata n).2.1
  have hsmall : ∀ᶠ n in atTop, r₀ n < δ := hr.eventually (gt_mem_nhds hδ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hsmall
  have he (n : ℕ) := hfamily (r₀ (n+M)) (ξ₀ (n+M)) (hrpos _)
    (hM _ (by omega)) (hfreq _)
  choose d hd using he
  refine ⟨s,g,C,N,p,χ,(fun n => r₀ (n+M)),(fun n => ξ₀ (n+M)),d,
    hs,hg,hC,hN,hp,ht,ha,h0,hω,hjet,herror,hr.comp (tendsto_add_atTop_nat M),?_⟩
  intro n
  have hdio := (hJdata (n+M)).2.2
  have hscale : (81/(1400*Real.pi))*(r₀ (n+M))^2 =
      (81/(700*Real.pi))*J (n+M) := by rw [hr2]; ring
  rw [hscale]
  exact ⟨hrpos _, hfreq _, hdio, hd n⟩

end HYM034.Foundation.Construction
