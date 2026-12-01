module

public import HYM034.Foundation.Proofs.ExactSymplectic
public import HYM034.Foundation.Proofs.RationalDomain

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem hasLiouvillePrimitiveAt_translation (a x : Plane) :
    HasLiouvillePrimitiveAt (fun y => a + y) (ContinuousLinearMap.id ℝ Plane)
      (fun y => a.2 * y.1) x := by
  have h : HasFDerivAt (fun y : Plane => a.2 * y.1) (a.2 • fstL) x :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul a.2
  unfold HasLiouvillePrimitiveAt
  convert h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [liouville, fstL]
  ring

def potentialLocalT (x : Plane) : ℝ :=
  x.1 + potentialT (O + x) - (T (O + x)).1

/-- The explicit primitive of the actual map survives the translation to
the elliptic fixed point. No independent exactness axiom is used. -/
theorem hasLiouvillePrimitiveAt_rationalT (x : Plane)
    (hx : 1 + (x.2 - x.1) ≠ 0) (hq : 1 + Q x ≠ 0) :
    HasLiouvillePrimitiveAt localT (rationalTDerivative x) potentialLocalT x := by
  have hv : (V (O + x)).2 ≠ 0 := by
    simpa only [V, O, Prod.fst_add, Prod.snd_add, zero_add, sub_eq_add_neg, add_assoc] using hx
  have hw : (WInv (sourceChart (V (O + x)))).2 ≠ 0 := by
    have he : (WInv (sourceChart (V (O + x)))).2 = 1 + Q x := by
      simp [WInv, sourceChart, V, O, Q, one_div]
      ring
    rw [he]
    exact hq
  have ht := hasFDerivAt_T (O + x) hv hw
  have htr : HasFDerivAt (fun y : Plane => O + y) (ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_add O
  have hp₁ := (hasLiouvillePrimitiveAt_translation O x).comp
    (hasLiouvillePrimitiveAt_T (O + x) hv hw) htr
  have hd₁ := ht.comp x htr
  have hp₂ := hp₁.comp (hasLiouvillePrimitiveAt_translation (-O) (T (O + x))) hd₁
  have hd₂ : HasFDerivAt localT (dT (O + x)) x := by
    have h := hd₁.sub_const O
    simpa only [Function.comp_def, localT, ContinuousLinearMap.comp_id] using! h
  have hder : dT (O + x) = rationalTDerivative x :=
    hd₂.unique (hasFDerivAt_rationalT x hx hq)
  have hfun : (fun y : Plane => -O + T (O + y)) = localT := by
    funext y
    simp only [localT, sub_eq_add_neg]
    exact add_comm _ _
  have hpot : (fun y : Plane => (O.2 * y.1 + potentialT (O + y)) +
      (-O).2 * (T (O + y)).1) = potentialLocalT := by
    funext y
    simp [potentialLocalT, O, sub_eq_add_neg]
  simpa only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, hder, hfun, hpot] using hp₂

theorem rational_exactness_on_curve {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hw : fourierNorm s (localWFourier a b) < 1)
    (hq : fourierNorm s (localQFourier a b) < 1) (x : ℝ) :
    HasLiouvillePrimitiveAt localT (rationalTDerivative (planeFourierSeries a b x))
      potentialLocalT (planeFourierSeries a b x) := by
  have hW := realFourierInverse_properties hs (by norm_num : (0 : ℝ) < 1)
    (weightedFourierSummable_sub hb ha) (realFourierCoefficients_sub hbr har) hw
  obtain ⟨_, _, hQ, hQr, _, hQval⟩ := localQFourier_properties hs ha hb har hbr hw
  have hI := realFourierInverse_properties hs (by norm_num : (0 : ℝ) < 1) hQ hQr hq
  apply hasLiouvillePrimitiveAt_rationalT
  · have h := hW.2.2.2.2 x
    change 1 + realFourierSeries (fun k => b k - a k) x ≠ 0 at h
    rw [realFourierSeries_sub hs hb ha] at h
    exact h
  · simpa only [hQval x] using hI.2.2.2.2 x

end HYM034.Foundation.Construction
