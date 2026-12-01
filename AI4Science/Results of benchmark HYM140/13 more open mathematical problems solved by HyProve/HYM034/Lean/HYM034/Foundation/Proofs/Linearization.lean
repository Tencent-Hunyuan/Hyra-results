module

public import HYM034.Foundation.Proofs.Coordinates

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def localT (x : Plane) : Plane := T (O + x) - O

def Q (x : Plane) : ℝ :=
  x.2 - x.1 - (x.1 + 1 - (1 + (x.2 - x.1))⁻¹) / 2

theorem localT_formula (x : Plane) :
    localT x = (x.1 - (1 + (x.2 - x.1))⁻¹ + (1 + Q x)⁻¹, Q x) := by
  have h₁ : 1 + x.2 - x.1 = 1 + (x.2 - x.1) := by ring
  ext <;> simp only [localT, T, O, V, HInv, sourceChart, sourceChartInv, WInv,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, zero_add, sub_zero,
    one_div, h₁]
  all_goals unfold Q; ring

def fstL : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
def sndL : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
def wL : Plane →L[ℝ] ℝ := sndL - fstL
def qL : Plane →L[ℝ] ℝ := (1 / 2 : ℝ) • sndL - fstL

def linearT : Plane →L[ℝ] Plane :=
  (fstL + (1 / 2 : ℝ) • sndL).prod qL

theorem linearT_apply (x : Plane) :
    linearT x = (x.1 + x.2 / 2, -x.1 + x.2 / 2) := by
  ext <;> simp [linearT, fstL, sndL, qL] <;> ring

theorem hasFDerivAt_Q : HasFDerivAt Q qL (0 : Plane) := by
  have hf : HasFDerivAt (fun x : Plane => x.1) fstL (0 : Plane) := hasFDerivAt_fst
  have hg : HasFDerivAt (fun x : Plane => x.2) sndL (0 : Plane) := hasFDerivAt_snd
  have hw : HasFDerivAt (fun x : Plane => x.2 - x.1) wL (0 : Plane) := hg.sub hf
  have hr : HasFDerivAt (fun x : Plane => (1 + (x.2 - x.1))⁻¹) (-wL) 0 := by
    simpa [Function.comp_def] using
      (hasDerivAt_inv (by norm_num : (1 : ℝ) ≠ 0)).comp_hasFDerivAt_of_eq
        (0 : Plane) (hw.const_add 1) (by norm_num)
  have h := hw.sub (((hf.add_const 1).sub hr).const_smul (1 / 2 : ℝ))
  have hd : wL - (1 / 2 : ℝ) • (fstL - -wL) = qL := by
    apply ContinuousLinearMap.ext
    intro x
    simp [qL, wL, fstL, sndL]
    ring
  convert h.congr_fderiv hd using 1
  funext x
  simp only [Q, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The derivative is computed from the rational map itself. -/
theorem hasFDerivAt_localT : HasFDerivAt localT linearT (0 : Plane) := by
  have hf : HasFDerivAt (fun x : Plane => x.1) fstL (0 : Plane) := hasFDerivAt_fst
  have hg : HasFDerivAt (fun x : Plane => x.2) sndL (0 : Plane) := hasFDerivAt_snd
  have hw : HasFDerivAt (fun x : Plane => x.2 - x.1) wL (0 : Plane) := hg.sub hf
  have hr : HasFDerivAt (fun x : Plane => (1 + (x.2 - x.1))⁻¹) (-wL) 0 := by
    simpa [Function.comp_def] using
      (hasDerivAt_inv (by norm_num : (1 : ℝ) ≠ 0)).comp_hasFDerivAt_of_eq
        (0 : Plane) (hw.const_add 1) (by norm_num)
  have hQ0 : Q (0 : Plane) = 0 := by norm_num [Q]
  have hs : HasFDerivAt (fun x : Plane => (1 + Q x)⁻¹) (-qL) 0 := by
    simpa [hQ0, Function.comp_def] using (hasDerivAt_inv (by simp [hQ0] : 1 + Q (0 : Plane) ≠ 0)).comp_hasFDerivAt
      (0 : Plane) (hasFDerivAt_Q.const_add 1)
  have h := ((hf.sub hr).add hs).prodMk hasFDerivAt_Q
  have hd : ((fstL - -wL) + -qL).prod qL = linearT := by
    apply ContinuousLinearMap.ext
    intro x
    ext <;> simp [linearT, qL, wL, fstL, sndL]
    ring
  convert h.congr_fderiv hd using 1
  funext x
  exact localT_formula x

theorem fderiv_localT : fderiv ℝ localT 0 = linearT := hasFDerivAt_localT.fderiv

end HYM034.Foundation.Construction
