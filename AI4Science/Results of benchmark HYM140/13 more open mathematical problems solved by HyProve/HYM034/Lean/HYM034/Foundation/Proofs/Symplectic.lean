module

public import HYM034.Foundation.Proofs.Analyticity

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def areaForm (v w : Plane) : ℝ := v.1 * w.2 - v.2 * w.1

def PreservesAreaForm (L : Plane →L[ℝ] Plane) : Prop :=
  ∀ v w, areaForm (L v) (L w) = areaForm v w

def dV : Plane →L[ℝ] Plane := fstL.prod (sndL - fstL)

def dWInv : Plane →L[ℝ] Plane := fstL.prod (sndL - (1 / 2 : ℝ) • fstL)

def dSource (q : ℝ) : Plane →L[ℝ] Plane :=
  (fstL - -((q ^ 2)⁻¹ • sndL)).prod sndL

def dSourceInv (q : ℝ) : Plane →L[ℝ] Plane :=
  (fstL + -((q ^ 2)⁻¹ • sndL)).prod sndL

theorem hasFDerivAt_V (x : Plane) : HasFDerivAt V dV x := by
  have hf : HasFDerivAt (fun x : Plane => x.1) fstL x := hasFDerivAt_fst
  have hg : HasFDerivAt (fun x : Plane => x.2) sndL x := hasFDerivAt_snd
  exact hf.prodMk (hg.sub hf)

theorem hasFDerivAt_WInv (x : Plane) : HasFDerivAt WInv dWInv x := by
  have hf : HasFDerivAt (fun x : Plane => x.1) fstL x := hasFDerivAt_fst
  have hg : HasFDerivAt (fun x : Plane => x.2) sndL x := hasFDerivAt_snd
  convert hf.prodMk (hg.sub ((hf.add_const 1).const_smul (1 / 2 : ℝ))) using 1
  · funext y
    ext <;> simp [WInv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rfl

theorem hasFDerivAt_sourceChart (x : Plane) (hx : x.2 ≠ 0) :
    HasFDerivAt sourceChart (dSource x.2) x := by
  have hf : HasFDerivAt (fun x : Plane => x.1) fstL x := hasFDerivAt_fst
  have hg : HasFDerivAt (fun x : Plane => x.2) sndL x := hasFDerivAt_snd
  have hi : HasFDerivAt (fun x : Plane => x.2⁻¹) (-((x.2 ^ 2)⁻¹ • sndL)) x := by
    simpa [Function.comp_def] using (hasDerivAt_inv hx).comp_hasFDerivAt x hg
  convert (hf.sub hi).prodMk hg using 1
  · funext y
    exact Prod.ext (by simp [sourceChart, one_div]) rfl
  · rfl

theorem hasFDerivAt_sourceChartInv (x : Plane) (hx : x.2 ≠ 0) :
    HasFDerivAt sourceChartInv (dSourceInv x.2) x := by
  have hf : HasFDerivAt (fun x : Plane => x.1) fstL x := hasFDerivAt_fst
  have hg : HasFDerivAt (fun x : Plane => x.2) sndL x := hasFDerivAt_snd
  have hi : HasFDerivAt (fun x : Plane => x.2⁻¹) (-((x.2 ^ 2)⁻¹ • sndL)) x := by
    simpa [Function.comp_def] using (hasDerivAt_inv hx).comp_hasFDerivAt x hg
  convert (hf.add hi).prodMk hg using 1
  · funext y
    exact Prod.ext (by simp [sourceChartInv, one_div]) rfl
  · rfl

theorem preservesAreaForm_dV : PreservesAreaForm dV := by
  intro v w
  simp [areaForm, dV, fstL, sndL]
  ring

theorem preservesAreaForm_dWInv : PreservesAreaForm dWInv := by
  intro v w
  simp [areaForm, dWInv, fstL, sndL]
  ring

theorem preservesAreaForm_dSource (q : ℝ) : PreservesAreaForm (dSource q) := by
  intro v w
  simp [areaForm, dSource, fstL, sndL]
  ring

theorem preservesAreaForm_dSourceInv (q : ℝ) : PreservesAreaForm (dSourceInv q) := by
  intro v w
  simp [areaForm, dSourceInv, fstL, sndL]
  ring

theorem PreservesAreaForm.comp {L M : Plane →L[ℝ] Plane}
    (hL : PreservesAreaForm L) (hM : PreservesAreaForm M) :
    PreservesAreaForm (L.comp M) := by
  intro v w
  exact (hL (M v) (M w)).trans (hM v w)

def dT (x : Plane) : Plane →L[ℝ] Plane :=
  (dSourceInv (WInv (sourceChart (V x))).2).comp
    (dWInv.comp ((dSource (V x).2).comp dV))

/-- The derivative of the genuine rational map at each regular point. -/
theorem hasFDerivAt_T (x : Plane) (hV : (V x).2 ≠ 0)
    (hW : (WInv (sourceChart (V x))).2 ≠ 0) : HasFDerivAt T (dT x) x := by
  have h₁ : HasFDerivAt (fun y => sourceChart (V y))
      ((dSource (V x).2).comp dV) x :=
    (hasFDerivAt_sourceChart _ hV).comp x (hasFDerivAt_V x)
  have h₂ : HasFDerivAt (fun y => WInv (sourceChart (V y)))
      (dWInv.comp ((dSource (V x).2).comp dV)) x :=
    (hasFDerivAt_WInv _).comp x h₁
  have h₃ := (hasFDerivAt_sourceChartInv (WInv (sourceChart (V x))) hW).comp
    (f := fun y : Plane => WInv (sourceChart (V y))) x h₂
  convert h₃ using 1
  · rfl
  · rfl

theorem preservesAreaForm_dT (x : Plane) : PreservesAreaForm (dT x) :=
  (preservesAreaForm_dSourceInv _).comp
    (preservesAreaForm_dWInv.comp ((preservesAreaForm_dSource _).comp preservesAreaForm_dV))

theorem fderiv_T_preservesAreaForm (x : Plane) (hV : (V x).2 ≠ 0)
    (hW : (WInv (sourceChart (V x))).2 ≠ 0) :
    PreservesAreaForm (fderiv ℝ T x) := by
  rw [(hasFDerivAt_T x hV hW).fderiv]
  exact preservesAreaForm_dT x

end HYM034.Foundation.Construction
