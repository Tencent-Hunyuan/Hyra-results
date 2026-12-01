module

public import HYM092.Weak
public import HYM092.Cell
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth periodic test functions form a real vector space. Derivatives
preserve periodicity and integration by parts on the fundamental square
has zero boundary contribution. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal

namespace HYM092

namespace SpaceTest

def functionSubmodule : Submodule ℝ (Plane → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ Periodic₂ f}
  zero_mem' := ⟨contDiff_const, fun _ => ⟨rfl,rfl⟩⟩
  add_mem' := by
    rintro f g ⟨hf,hpf⟩ ⟨hg,hpg⟩
    refine ⟨hf.add hg, ?_⟩
    intro x
    simp [Pi.add_apply, (hpf x).1, (hpf x).2, (hpg x).1, (hpg x).2]
  smul_mem' := by
    rintro c f ⟨hf,hpf⟩
    refine ⟨hf.const_smul c, ?_⟩
    intro x
    simp [Pi.smul_apply, (hpf x).1, (hpf x).2]

def equivFunctionSubmodule : SpaceTest ≃ functionSubmodule where
  toFun f := ⟨f.val, f.smooth, f.periodic⟩
  invFun f := ⟨f.1,f.2.1,f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup SpaceTest := equivFunctionSubmodule.addCommGroup
instance : Module ℝ SpaceTest := equivFunctionSubmodule.addEquiv.module ℝ

@[simp] theorem val_zero : (0 : SpaceTest).val = 0 := rfl
@[simp] theorem val_add (f g : SpaceTest) : (f+g).val = f.val + g.val := rfl
@[simp] theorem val_smul (c : ℝ) (f : SpaceTest) : (c • f).val = c • f.val := rfl
@[simp] theorem val_neg (f : SpaceTest) : (-f).val = -f.val := rfl
@[simp] theorem val_sub (f g : SpaceTest) : (f-g).val = f.val - g.val := rfl

def valLinear : SpaceTest →ₗ[ℝ] (Plane → ℝ) where
  toFun := val
  map_add' := val_add
  map_smul' := val_smul

theorem fderiv_periodic (f : SpaceTest) (x : Plane) :
    fderiv ℝ f.val (x.1+1,x.2) = fderiv ℝ f.val x ∧
    fderiv ℝ f.val (x.1,x.2+1) = fderiv ℝ f.val x := by
  have addx (z : Plane) : z + ((1,0) : Plane) = (z.1 + 1, z.2) := by
    change (z.1 + 1, z.2 + 0) = _
    rw [add_zero]
  have addy (z : Plane) : z + ((0,1) : Plane) = (z.1, z.2 + 1) := by
    change (z.1 + 0, z.2 + 1) = _
    rw [add_zero]
  have hx : (fun z : Plane => f.val (z + (1,0))) = f.val := by
    funext z
    rw [addx]; exact (f.periodic z).1
  have hy : (fun z : Plane => f.val (z + (0,1))) = f.val := by
    funext z
    rw [addy]; exact (f.periodic z).2
  constructor
  · simpa only [addx] using ((fderiv_comp_add_right (𝕜:=ℝ) (f:=f.val) (x:=x) (1,0)).symm.trans
      (congrArg (fun p : Plane → ℝ => fderiv ℝ p x) hx))
  · simpa only [addy] using ((fderiv_comp_add_right (𝕜:=ℝ) (f:=f.val) (x:=x) (0,1)).symm.trans
      (congrArg (fun p : Plane → ℝ => fderiv ℝ p x) hy))

def derivX (f : SpaceTest) : SpaceTest where
  val := dx f.val
  smooth := smooth_dx f.smooth
  periodic := fun x => ⟨congrArg (fun D : Plane →L[ℝ] ℝ => D (1,0)) (f.fderiv_periodic x).1,
    congrArg (fun D : Plane →L[ℝ] ℝ => D (1,0)) (f.fderiv_periodic x).2⟩

def derivY (f : SpaceTest) : SpaceTest where
  val := dy f.val
  smooth := smooth_dy f.smooth
  periodic := fun x => ⟨congrArg (fun D : Plane →L[ℝ] ℝ => D (0,1)) (f.fderiv_periodic x).1,
    congrArg (fun D : Plane →L[ℝ] ℝ => D (0,1)) (f.fderiv_periodic x).2⟩

def mul (f g : SpaceTest) : SpaceTest where
  val := f.val * g.val
  smooth := f.smooth.mul g.smooth
  periodic := by
    intro x
    simp [Pi.mul_apply, (f.periodic x).1, (f.periodic x).2, (g.periodic x).1, (g.periodic x).2]

def directionalLinear (v : Plane) : SpaceTest →ₗ[ℝ] (Plane → ℝ) where
  toFun f x := fderiv ℝ f.val x v
  map_add' f g := by
    funext x
    simp only [val_add, fderiv_add (f.smooth.differentiable (by simp) x)
      (g.smooth.differentiable (by simp) x), add_apply, Pi.add_apply]
  map_smul' c f := by
    funext x
    simp only [val_smul, fderiv_const_smul (f.smooth.differentiable (by simp) x) c,
      smul_apply, Pi.smul_apply, RingHom.id_apply]

def dxLinear : SpaceTest →ₗ[ℝ] (Plane → ℝ) := directionalLinear (1,0)
def dyLinear : SpaceTest →ₗ[ℝ] (Plane → ℝ) := directionalLinear (0,1)

@[simp] theorem dxLinear_apply (f : SpaceTest) : dxLinear f = dx f.val := rfl
@[simp] theorem dyLinear_apply (f : SpaceTest) : dyLinear f = dy f.val := rfl

theorem dx_mul (f g : SpaceTest) (x : Plane) : dx (f.mul g).val x =
    dx f.val x * g.val x + f.val x * dx g.val x := by
  unfold dx mul
  rw [fderiv_mul (f.smooth.differentiable (by simp) x) (g.smooth.differentiable (by simp) x)]
  simp [mul_comm, add_comm]

theorem dy_mul (f g : SpaceTest) (x : Plane) : dy (f.mul g).val x =
    dy f.val x * g.val x + f.val x * dy g.val x := by
  unfold dy mul
  rw [fderiv_mul (f.smooth.differentiable (by simp) x) (g.smooth.differentiable (by simp) x)]
  simp [mul_comm, add_comm]

theorem sliceX (f : SpaceTest) (a b : ℝ) :
    HasDerivAt (fun t => f.val (t,b)) (dx f.val (a,b)) a :=
  (f.smooth.differentiable (by simp) (a,b)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))

theorem sliceY (f : SpaceTest) (a b : ℝ) :
    HasDerivAt (fun t => f.val (a,t)) (dy f.val (a,b)) b :=
  (f.smooth.differentiable (by simp) (a,b)).hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))

end SpaceTest

theorem integrable_cell_cont {f : Plane → ℝ} (hf : Continuous f) : Integrable f cellVol :=
  hf.continuousOn.integrableOn_compact compact_cell

private theorem ftc_periodic {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') (he : f (1/2) = f (-(1:ℝ)/2)) :
    ∫ t in Icc (-(1:ℝ)/2) (1/2), f' t = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable ..), he]
  exact sub_self _

theorem cell_integral_dx (f : SpaceTest) : ∫ x, dx f.val x ∂cellVol = 0 := by
  have h := integrable_cell_cont (smooth_dx f.smooth).continuous
  rw [cellVol_eq_prod] at h ⊢
  rw [integral_prod_symm _ h]
  have zeroRow (y : ℝ) : ∫ x in Icc (-(1:ℝ)/2) (1/2), dx f.val (x,y) = 0 := by
    apply ftc_periodic (fun x => f.sliceX x y)
      ((smooth_dx f.smooth).continuous.comp (continuous_id.prodMk continuous_const))
    convert (f.periodic (-(1:ℝ)/2,y)).1 using 1; norm_num
  simp only [zeroRow, integral_zero]

theorem cell_integral_dy (f : SpaceTest) : ∫ x, dy f.val x ∂cellVol = 0 := by
  have h := integrable_cell_cont (smooth_dy f.smooth).continuous
  rw [cellVol_eq_prod] at h ⊢
  rw [integral_prod _ h]
  have zeroRow (x : ℝ) : ∫ y in Icc (-(1:ℝ)/2) (1/2), dy f.val (x,y) = 0 := by
    apply ftc_periodic (fun y => f.sliceY x y)
      ((smooth_dy f.smooth).continuous.comp (continuous_const.prodMk continuous_id))
    convert (f.periodic (x,-(1:ℝ)/2)).2 using 1; norm_num
  simp only [zeroRow, integral_zero]

theorem cell_integral_dx_mul (f g : SpaceTest) :
    (∫ x, dx f.val x * g.val x ∂cellVol) = -(∫ x, f.val x * dx g.val x ∂cellVol) := by
  have h := cell_integral_dx (f.mul g)
  simp_rw [SpaceTest.dx_mul] at h
  rw [integral_add (f := fun x => dx f.val x * g.val x) (g := fun x => f.val x * dx g.val x)
    (integrable_cell_cont ((smooth_dx f.smooth).continuous.mul g.smooth.continuous))
    (integrable_cell_cont (f.smooth.continuous.mul (smooth_dx g.smooth).continuous))] at h
  linarith

theorem cell_integral_dy_mul (f g : SpaceTest) :
    (∫ x, dy f.val x * g.val x ∂cellVol) = -(∫ x, f.val x * dy g.val x ∂cellVol) := by
  have h := cell_integral_dy (f.mul g)
  simp_rw [SpaceTest.dy_mul] at h
  rw [integral_add (f := fun x => dy f.val x * g.val x) (g := fun x => f.val x * dy g.val x)
    (integrable_cell_cont ((smooth_dy f.smooth).continuous.mul g.smooth.continuous))
    (integrable_cell_cont (f.smooth.continuous.mul (smooth_dy g.smooth).continuous))] at h
  linarith

theorem cell_integral_grad (f g : SpaceTest) :
    (∫ x, dx f.val x * dx g.val x ∂cellVol) + (∫ x, dy f.val x * dy g.val x ∂cellVol) =
    -(∫ x, f.val x * lap g.val x ∂cellVol) := by
  have hx := cell_integral_dx_mul f g.derivX
  have hy := cell_integral_dy_mul f g.derivY
  dsimp only [SpaceTest.derivX, SpaceTest.derivY] at hx hy
  simp only [lap, mul_add]
  rw [integral_add (f := fun x => f.val x * dx (dx g.val) x)
    (g := fun x => f.val x * dy (dy g.val) x)
    (integrable_cell_cont (f.smooth.continuous.mul (smooth_dx (smooth_dx g.smooth)).continuous))
    (integrable_cell_cont (f.smooth.continuous.mul (smooth_dy (smooth_dy g.smooth)).continuous))]
  linarith

theorem divergenceFree_self_drift {b : Velocity} (hb : DivergenceFree b) (φ : SpaceTest) :
    (∫ x, (b (project x)).1 * (φ.val x * dx φ.val x) ∂cellVol) +
    (∫ x, (b (project x)).2 * (φ.val x * dy φ.val x) ∂cellVol) = 0 := by
  have h := hb (φ.mul φ)
  dsimp only [pairing] at h
  simp_rw [SpaceTest.dx_mul, SpaceTest.dy_mul] at h
  have h1 : ∀ x : Plane, (b (project x)).1 * (dx φ.val x * φ.val x + φ.val x * dx φ.val x) =
      2 * ((b (project x)).1 * (φ.val x * dx φ.val x)) := by intro x; ring
  have h2 : ∀ x : Plane, (b (project x)).2 * (dy φ.val x * φ.val x + φ.val x * dy φ.val x) =
      2 * ((b (project x)).2 * (φ.val x * dy φ.val x)) := by intro x; ring
  simp_rw [h1, h2, integral_const_mul] at h
  linarith

end HYM092
