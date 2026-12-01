module

public import HYM034.Foundation.Proofs.Symplectic

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- The Liouville one-form `q ds`, represented by a continuous linear map. -/
def liouville (x : Plane) : Plane →L[ℝ] ℝ := x.2 • fstL

def potentialV (x : Plane) : ℝ := -(x.1 ^ 2) / 2
def potentialWInv (x : Plane) : ℝ := -(x.1 ^ 2) / 4 - x.1 / 2
def potentialSource (x : Plane) : ℝ := Real.log x.2
def potentialSourceInv (x : Plane) : ℝ := -Real.log x.2

/-- An explicit primitive for the difference between the pullback and original
Liouville forms. This is an identity of actual derivatives. -/
def HasLiouvillePrimitiveAt (F : Plane → Plane) (dF : Plane →L[ℝ] Plane)
    (P : Plane → ℝ) (x : Plane) : Prop :=
  HasFDerivAt P ((liouville (F x)).comp dF - liouville x) x

theorem hasLiouvillePrimitiveAt_V (x : Plane) :
    HasLiouvillePrimitiveAt V dV potentialV x := by
  have hf : HasFDerivAt (fun y : Plane => y.1) fstL x := hasFDerivAt_fst
  have h := (hf.pow 2).neg.const_smul (1 / 2 : ℝ)
  have he : (1 / 2 : ℝ) • -(((2 : ℕ) • x.1 ^ (2 - 1)) • fstL) =
      (liouville (V x)).comp dV - liouville x := by
    apply ContinuousLinearMap.ext
    intro v
    simp [liouville, dV, V, fstL, sndL]
    ring
  unfold HasLiouvillePrimitiveAt
  convert h.congr_fderiv he using 1
  funext y
  simp only [potentialV, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem hasLiouvillePrimitiveAt_WInv (x : Plane) :
    HasLiouvillePrimitiveAt WInv dWInv potentialWInv x := by
  have hf : HasFDerivAt (fun y : Plane => y.1) fstL x := hasFDerivAt_fst
  have h := ((hf.pow 2).neg.const_smul (1 / 4 : ℝ)).sub
    (hf.const_smul (1 / 2 : ℝ))
  have he : (1 / 4 : ℝ) • -(((2 : ℕ) • x.1 ^ (2 - 1)) • fstL) - (1 / 2 : ℝ) • fstL =
      (liouville (WInv x)).comp dWInv - liouville x := by
    apply ContinuousLinearMap.ext
    intro v
    simp [liouville, dWInv, WInv, fstL, sndL]
    ring
  unfold HasLiouvillePrimitiveAt
  convert h.congr_fderiv he using 1
  funext y
  simp only [potentialWInv, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem hasLiouvillePrimitiveAt_sourceChart (x : Plane) (hx : x.2 ≠ 0) :
    HasLiouvillePrimitiveAt sourceChart (dSource x.2) potentialSource x := by
  have hg : HasFDerivAt (fun y : Plane => y.2) sndL x := hasFDerivAt_snd
  have h : HasFDerivAt potentialSource (x.2⁻¹ • sndL) x :=
    (Real.hasDerivAt_log hx).comp_hasFDerivAt x hg
  have he : x.2⁻¹ • sndL =
      (liouville (sourceChart x)).comp (dSource x.2) - liouville x := by
    apply ContinuousLinearMap.ext
    intro v
    simp [liouville, sourceChart, dSource, fstL, sndL]
    field_simp
  exact h.congr_fderiv he

theorem hasLiouvillePrimitiveAt_sourceChartInv (x : Plane) (hx : x.2 ≠ 0) :
    HasLiouvillePrimitiveAt sourceChartInv (dSourceInv x.2) potentialSourceInv x := by
  have hg : HasFDerivAt (fun y : Plane => y.2) sndL x := hasFDerivAt_snd
  have h : HasFDerivAt potentialSource (x.2⁻¹ • sndL) x :=
    (Real.hasDerivAt_log hx).comp_hasFDerivAt x hg
  have he : -(x.2⁻¹ • sndL) =
      (liouville (sourceChartInv x)).comp (dSourceInv x.2) - liouville x := by
    apply ContinuousLinearMap.ext
    intro v
    simp [liouville, sourceChartInv, dSourceInv, fstL, sndL]
    field_simp
  exact h.neg.congr_fderiv he

theorem HasLiouvillePrimitiveAt.comp {F G : Plane → Plane}
    {dF dG : Plane →L[ℝ] Plane} {P Q : Plane → ℝ} {x : Plane}
    (hF : HasLiouvillePrimitiveAt F dF P x)
    (hG : HasLiouvillePrimitiveAt G dG Q (F x))
    (hdF : HasFDerivAt F dF x) :
    HasLiouvillePrimitiveAt (fun y => G (F y)) (dG.comp dF)
      (fun y => P y + Q (F y)) x := by
  unfold HasLiouvillePrimitiveAt at hF hG ⊢
  have h := hF.add (HasFDerivAt.comp x hG hdF)
  have he : ((liouville (F x)).comp dF - liouville x) +
      ((liouville (G (F x))).comp dG - liouville (F x)).comp dF =
      (liouville (G (F x))).comp (dG.comp dF) - liouville x := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply]
    ring
  exact h.congr_fderiv he

def potentialT (x : Plane) : ℝ :=
  potentialV x + potentialSource (V x) + potentialWInv (sourceChart (V x)) +
    potentialSourceInv (WInv (sourceChart (V x)))

theorem hasLiouvillePrimitiveAt_T (x : Plane) (hV : (V x).2 ≠ 0)
    (hW : (WInv (sourceChart (V x))).2 ≠ 0) :
    HasLiouvillePrimitiveAt T (dT x) potentialT x := by
  have h₁ := (hasLiouvillePrimitiveAt_V x).comp
    (hasLiouvillePrimitiveAt_sourceChart (V x) hV) (hasFDerivAt_V x)
  have hd₁ : HasFDerivAt (fun y => sourceChart (V y))
      ((dSource (V x).2).comp dV) x :=
    (hasFDerivAt_sourceChart (V x) hV).comp x (hasFDerivAt_V x)
  have h₂ := h₁.comp (hasLiouvillePrimitiveAt_WInv (sourceChart (V x))) hd₁
  have hd₂ := (hasFDerivAt_WInv (sourceChart (V x))).comp
    (f := fun y : Plane => sourceChart (V y)) x hd₁
  convert h₂.comp (hasLiouvillePrimitiveAt_sourceChartInv (WInv (sourceChart (V x))) hW) hd₂ using 1
  all_goals rfl

end HYM034.Foundation.Construction
