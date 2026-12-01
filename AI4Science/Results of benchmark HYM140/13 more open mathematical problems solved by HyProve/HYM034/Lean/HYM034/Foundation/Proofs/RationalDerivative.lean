module

public import HYM034.Foundation.Proofs.Symplectic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def rationalQDerivative (x : Plane) : Plane →L[ℝ] ℝ :=
  wL - (1 / 2 : ℝ) • (fstL + ((1 + (x.2 - x.1)) ^ 2)⁻¹ • wL)

def rationalTDerivative (x : Plane) : Plane →L[ℝ] Plane :=
  (fstL + ((1 + (x.2 - x.1)) ^ 2)⁻¹ • wL -
    ((1 + Q x) ^ 2)⁻¹ • rationalQDerivative x).prod (rationalQDerivative x)

theorem hasFDerivAt_rationalQ (x : Plane) (hx : 1 + (x.2 - x.1) ≠ 0) :
    HasFDerivAt Q (rationalQDerivative x) x := by
  have hf : HasFDerivAt (fun y : Plane => y.1) fstL x := hasFDerivAt_fst
  have hg : HasFDerivAt (fun y : Plane => y.2) sndL x := hasFDerivAt_snd
  have hw : HasFDerivAt (fun y : Plane => y.2 - y.1) wL x := hg.sub hf
  have hi : HasFDerivAt (fun y : Plane => (1 + (y.2 - y.1))⁻¹)
      (-(((1 + (x.2 - x.1)) ^ 2)⁻¹ • wL)) x := by
    simpa [Function.comp_def] using (hasDerivAt_inv hx).comp_hasFDerivAt x (hw.const_add 1)
  have h := hw.sub (((hf.add_const 1).sub hi).const_smul (1 / 2 : ℝ))
  have hd : wL - (1 / 2 : ℝ) • (fstL - -(((1 + (x.2 - x.1)) ^ 2)⁻¹ • wL)) =
      rationalQDerivative x := by simp [rationalQDerivative]
  convert! h.congr_fderiv hd using 1
  funext y
  simp only [Q, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem hasFDerivAt_rationalT (x : Plane) (hx : 1 + (x.2 - x.1) ≠ 0)
    (hq : 1 + Q x ≠ 0) : HasFDerivAt localT (rationalTDerivative x) x := by
  have hf : HasFDerivAt (fun y : Plane => y.1) fstL x := hasFDerivAt_fst
  have hg : HasFDerivAt (fun y : Plane => y.2) sndL x := hasFDerivAt_snd
  have hw : HasFDerivAt (fun y : Plane => y.2 - y.1) wL x := hg.sub hf
  have hi : HasFDerivAt (fun y : Plane => (1 + (y.2 - y.1))⁻¹)
      (-(((1 + (x.2 - x.1)) ^ 2)⁻¹ • wL)) x := by
    simpa [Function.comp_def] using (hasDerivAt_inv hx).comp_hasFDerivAt x (hw.const_add 1)
  have hQ := hasFDerivAt_rationalQ x hx
  have hj : HasFDerivAt (fun y : Plane => (1 + Q y)⁻¹)
      (-(((1 + Q x) ^ 2)⁻¹ • rationalQDerivative x)) x := by
    simpa [Function.comp_def] using (hasDerivAt_inv hq).comp_hasFDerivAt x (hQ.const_add 1)
  have h := ((hf.sub hi).add hj).prodMk hQ
  have hd : ((fstL - -(((1 + (x.2 - x.1)) ^ 2)⁻¹ • wL)) +
      -(((1 + Q x) ^ 2)⁻¹ • rationalQDerivative x)).prod (rationalQDerivative x) =
      rationalTDerivative x := by simp [rationalTDerivative, sub_eq_add_neg]
  convert! h.congr_fderiv hd using 1
  funext y
  exact localT_formula y

end HYM034.Foundation.Construction
