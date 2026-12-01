module

public import HYM034.Foundation.Proofs.RationalTaylorBound
public import HYM034.Foundation.Proofs.RationalDomain
public import HYM034.Foundation.Proofs.AnalyticNewtonStep

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- A quantitative Newton step for the actual rational map. The Taylor
remainder is proved here, rather than supplied as an independent hypothesis.
The linear residual and the analytic domain hypotheses remain explicit. -/
theorem rational_newton_step {ξ s c m : ℝ}
    {S a b u v ka kb va vb wa wb : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c)
    (hS : WeightedFourierSummable s S) (ha : WeightedFourierSummable s a)
    (hb : WeightedFourierSummable s b) (hu : WeightedFourierSummable s u)
    (hv : WeightedFourierSummable s v) (hka : WeightedFourierSummable s ka)
    (hkb : WeightedFourierSummable s kb) (hva : WeightedFourierSummable s va)
    (hvb : WeightedFourierSummable s vb) (hwa : WeightedFourierSummable s wa)
    (hwb : WeightedFourierSummable s wb)
    (hSr : RealFourierCoefficients S) (har : RealFourierCoefficients a)
    (hbr : RealFourierCoefficients b) (hur : RealFourierCoefficients u)
    (hvr : RealFourierCoefficients v) (hkar : RealFourierCoefficients ka)
    (hkbr : RealFourierCoefficients kb) (hvar : RealFourierCoefficients va)
    (hvbr : RealFourierCoefficients vb) (hwar : RealFourierCoefficients wa)
    (hwbr : RealFourierCoefficients wb)
    (hsmall : fourierNorm s a ≤ 1 / 2)
    (hdenV : fourierNorm s (tangentSquareRemainder c va vb) < c)
    (hdenW : fourierNorm s (tangentSquareRemainder c wa wb) < c)
    (hkW : fourierNorm s (localWFourier ka kb) ≤ 1 / 2)
    (hkQ : fourierNorm s (localQFourier ka kb) ≤ 1 / 2)
    (hnW : fourierNorm s (localWFourier
      (fun k => ka k + frameFirstCoeff c va vb u v k)
      (fun k => kb k + frameSecondCoeff c va vb u v k)) ≤ 1 / 2)
    (hnQ : fourierNorm s (localQFourier
      (fun k => ka k + frameFirstCoeff c va vb u v k)
      (fun k => kb k + frameSecondCoeff c va vb u v k)) ≤ 1 / 2)
    (hshift : ∀ x, planeFourierSeries va vb (x + ξ) = planeFourierSeries wa wb x)
    (hderror : ∀ x, reducedError (rationalTDerivative (planeFourierSeries ka kb x))
      (planeFourierSeries va vb x) (planeFourierSeries va vb (x + ξ)) = planeFourierSeries a b x)
    (hshear : ∀ x, reducedShear (rationalTDerivative (planeFourierSeries ka kb x))
      (planeFourierSeries va vb x) (planeFourierSeries va vb (x + ξ)) = realFourierSeries S x)
    (hres : ∀ x, triangularResidual (curveDefect localT (planeFourierSeries ka kb) ξ x)
      (planeFourierSeries va vb (x + ξ)) (realFourierSeries S x)
      (planeFourierSeries u v x) (planeFourierSeries u v (x + ξ)) = (0, m)) :
    ∃ e₁ e₂ : ℤ → ℂ, WeightedFourierSummable s e₁ ∧ WeightedFourierSummable s e₂ ∧
      RealFourierCoefficients e₁ ∧ RealFourierCoefficients e₂ ∧
      (∀ x, planeFourierSeries e₁ e₂ x = curveDefect localT
        (fun t => planeFourierSeries ka kb t +
          tangentFrame (planeFourierSeries va vb t) (planeFourierSeries u v t)) ξ x) ∧
      max (fourierNorm s e₁) (fourierNorm s e₂) ≤
        analyticFrameBound s c wa wb *
          ((3 + 2 * fourierNorm s S) * max (fourierNorm s a) (fourierNorm s b) *
            max (fourierNorm s u) (fourierNorm s v) + |m|) +
          500 * (analyticFrameBound s c va vb * max (fourierNorm s u) (fourierNorm s v)) ^ 2 := by
  let p := frameFirstCoeff c va vb u v
  let q := frameSecondCoeff c va vb u v
  let na := fun k => ka k + p k
  let nb := fun k => kb k + q k
  obtain ⟨hp, hq, hpr, hqr, _, _, hphys⟩ :=
    frameCoeff_properties hs hc hva hvb hu hv hvar hvbr hur hvr hdenV
  have hna : WeightedFourierSummable s na := weightedFourierSummable_add hka hp
  have hnb : WeightedFourierSummable s nb := weightedFourierSummable_add hkb hq
  have hnar : RealFourierCoefficients na := realFourierCoefficients_add hkar hpr
  have hnbr : RealFourierCoefficients nb := realFourierCoefficients_add hkbr hqr
  have hn := rational_taylor_bound hs hka hkb hna hnb hkar hkbr hnar hnbr hkW hnW hkQ hnQ
  simp only [na, nb, add_sub_cancel_left] at hn
  have hnorm := frameCoeff_norm_max hs hc hva hvb hu hv hvar hvbr hur hvr hdenV
  have hR : max (fourierNorm s (localTTaylorFourier ka kb na nb))
      (fourierNorm s (localQTaylorFourier ka kb na nb)) ≤
        500 * (analyticFrameBound s c va vb * max (fourierNorm s u) (fourierNorm s v)) ^ 2 := by
    apply hn.trans
    gcongr
    exact (fourierNorm_nonneg s p).trans (le_max_left _ _)
  obtain ⟨hr₁, hr₂, hr₁r, hr₂r, hrep⟩ := rational_taylor_represents hs hka hkb hna hnb
    hkar hkbr hnar hnbr (by linarith) (by linarith) (by linarith) (by linarith)
  have himm := (tangentSquareInverse_properties hs hc hva hvb hvar hvbr hdenV).2.2.2.2
  have hrem : ∀ x, mapTaylorRemainder localT (rationalTDerivative (planeFourierSeries ka kb x))
      (planeFourierSeries ka kb x) (tangentFrame (planeFourierSeries va vb x) (planeFourierSeries u v x)) =
        planeFourierSeries (localTTaylorFourier ka kb na nb) (localQTaylorFourier ka kb na nb) x := by
    intro x
    have hh := hrep x
    have hnval : planeFourierSeries na nb x = planeFourierSeries ka kb x + planeFourierSeries p q x :=
      planeFourierSeries_add hs hka hkb hp hq x
    rw [hnval, add_sub_cancel_left, hphys x] at hh
    exact hh.symm
  obtain ⟨e₁, e₂, he₁, he₂, he₁r, he₂r, hev, heb⟩ := analytic_newton_step hs hc
    hS ha hb hu hv hwa hwb hr₁ hr₂ hSr har hbr hur hvr hwar hwbr hr₁r hr₂r hsmall hdenW
    (fun x => rationalTDerivative_preservesArea (planeFourierSeries ka kb x)) himm hshift hderror hshear hres hrem
  exact ⟨e₁, e₂, he₁, he₂, he₁r, he₂r, hev, heb.trans (add_le_add le_rfl hR)⟩

end HYM034.Foundation.Construction
