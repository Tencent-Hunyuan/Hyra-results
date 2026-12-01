module

public import HYM034.Foundation.Spec

@[expose] public section

noncomputable section

namespace HYM034.Foundation
namespace Construction

def O : Plane := (0, 1)
def p₁ : Plane := (0, 0)
def p₂ : Plane := (1, 0)

def psi (x : Plane) : Plane := (x.1 * x.2, x.2)
def psiInv (x : Plane) : Plane := (x.1 / x.2, x.2)

def sourceChart (x : Plane) : Plane := (x.1 - 1 / x.2, x.2)
def sourceChartInv (x : Plane) : Plane := (x.1 + 1 / x.2, x.2)

def V (x : Plane) : Plane := (x.1, x.2 - x.1)
def VInv (x : Plane) : Plane := (x.1, x.2 + x.1)

def W (x : Plane) : Plane := (x.1, x.2 + (x.1 + 1) / 2)
def WInv (x : Plane) : Plane := (x.1, x.2 - (x.1 + 1) / 2)

def H (x : Plane) : Plane := sourceChartInv (W (sourceChart x))
def HInv (x : Plane) : Plane := sourceChartInv (WInv (sourceChart x))
def T (x : Plane) : Plane := HInv (V x)

@[simp] theorem sourceChartInv_sourceChart (x : Plane) :
    sourceChartInv (sourceChart x) = x := by
  ext <;> simp [sourceChart, sourceChartInv]

@[simp] theorem sourceChart_sourceChartInv (x : Plane) :
    sourceChart (sourceChartInv x) = x := by
  ext <;> simp [sourceChart, sourceChartInv]

@[simp] theorem VInv_V (x : Plane) : VInv (V x) = x := by
  ext <;> simp [VInv, V]

@[simp] theorem V_VInv (x : Plane) : V (VInv x) = x := by
  ext <;> simp [VInv, V]

@[simp] theorem WInv_W (x : Plane) : WInv (W x) = x := by
  ext <;> simp [WInv, W]

@[simp] theorem W_WInv (x : Plane) : W (WInv x) = x := by
  ext <;> simp [WInv, W]

@[simp] theorem HInv_H (x : Plane) : HInv (H x) = x := by
  simp [H, HInv]

@[simp] theorem H_HInv (x : Plane) : H (HInv x) = x := by
  simp [H, HInv]

@[simp] theorem H_T (x : Plane) : H (T x) = V x := by simp [T]

theorem V_injective : Function.Injective V := Function.LeftInverse.injective VInv_V
theorem H_injective : Function.Injective H := Function.LeftInverse.injective HInv_H

@[simp] theorem psiInv_psi (x : Plane) (hq : x.2 ≠ 0) : psiInv (psi x) = x := by
  ext <;> simp [psi, psiInv, hq]

@[simp] theorem psi_psiInv (x : Plane) (hq : x.2 ≠ 0) : psi (psiInv x) = x := by
  ext <;> simp [psi, psiInv, hq]

@[simp] theorem V_O : V O = O := by norm_num [V, O]
@[simp] theorem H_O : H O = O := by norm_num [H, W, sourceChart, sourceChartInv, O]
@[simp] theorem T_O : T O = O := by norm_num [T, HInv, V, WInv, sourceChart, sourceChartInv, O]

/-- Set-theoretic step (1.5) to (1.6), with no geometric assumption hidden. -/
theorem images_eq_of_invariant (A : Set Plane) (hA : T '' A = A) :
    V '' A = H '' A := by
  calc
    V '' A = H '' (T '' A) := by simp [Set.image_image]
    _ = H '' A := by rw [hA]

theorem sourceLine_eq_horizontal : sourceLine p₁ p₂ = {x : Plane | x.2 = 0} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    simp [p₁, p₂]
  · intro hx
    refine ⟨x.1, ?_⟩
    ext <;> simp_all [p₁, p₂]

theorem disjoint_sourceLine_of_positive (K : Set Plane) (hK : ∀ x ∈ K, 0 < x.2) :
    Disjoint (sourceLine p₁ p₂) K := by
  rw [sourceLine_eq_horizontal]
  apply Set.disjoint_left.mpr
  intro x hx hmem
  have := hK x hmem
  change x.2 = 0 at hx
  linarith

end Construction
end HYM034.Foundation
