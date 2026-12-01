module

public import HYM034.Foundation.Proofs.HomogeneousComposition

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

structure ShearTerm where
  l : ℝ
  m : ℝ
  a : ℝ

def shearProduct (n : ℕ) : List ShearTerm → Plane → Plane
  | [] => id
  | t :: ts => hamiltonianShear t.l t.m t.a n ∘ shearProduct n ts

def shearProductInv (n : ℕ) : List ShearTerm → Plane → Plane
  | [] => id
  | t :: ts => shearProductInv n ts ∘ hamiltonianShear t.l t.m (-t.a) n

def shearProductField (n : ℕ) : List ShearTerm → Plane → Plane
  | [] => 0
  | t :: ts => fun z => homogeneousShearField t.l t.m t.a n z + shearProductField n ts z

theorem shearProduct_inverse (n : ℕ) (ts : List ShearTerm) :
    Function.LeftInverse (shearProductInv n ts) (shearProduct n ts) ∧
      Function.RightInverse (shearProductInv n ts) (shearProduct n ts) := by
  induction ts with
  | nil => constructor <;> intro z <;> rfl
  | cons t ts ih =>
    constructor
    · intro z
      change shearProductInv n ts
        (hamiltonianShear t.l t.m (-t.a) n
          (hamiltonianShear t.l t.m t.a n (shearProduct n ts z))) = z
      rw [(hamiltonianShear_inverse t.l t.m t.a n).1, ih.1]
    · intro z
      change hamiltonianShear t.l t.m t.a n
        (shearProduct n ts (shearProductInv n ts
          (hamiltonianShear t.l t.m (-t.a) n z))) = z
      rw [ih.2, (hamiltonianShear_inverse t.l t.m t.a n).2]

theorem analyticAt_shearProduct (n : ℕ) (ts : List ShearTerm) (z : Plane) :
    AnalyticAt ℝ (shearProduct n ts) z := by
  induction ts generalizing z with
  | nil => exact analyticAt_id
  | cons t ts ih =>
    exact (analyticAt_hamiltonianShear t.l t.m t.a n _).comp (ih z)

theorem analyticAt_shearProductInv (n : ℕ) (ts : List ShearTerm) (z : Plane) :
    AnalyticAt ℝ (shearProductInv n ts) z := by
  induction ts generalizing z with
  | nil => exact analyticAt_id
  | cons t ts ih =>
    exact (ih _).comp (analyticAt_hamiltonianShear t.l t.m (-t.a) n z)

theorem shearProduct_preserves_area (n : ℕ) (ts : List ShearTerm) (z : Plane) :
    PreservesFormAt areaForm (shearProduct n ts) z := by
  induction ts generalizing z with
  | nil =>
    refine ⟨differentiableAt_id, ?_⟩
    intro v w
    simp only [shearProduct, fderiv_id, ContinuousLinearMap.id_apply]
  | cons t ts ih =>
    exact (hamiltonianShear_preserves_area t.l t.m t.a n _).comp (ih z)

theorem shearProduct_zero {n : ℕ} (hn : 0 < n) (ts : List ShearTerm) :
    shearProduct n ts 0 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [shearProduct, Function.comp_apply, ih, hamiltonianShear_zero _ _ _ hn]

theorem shearProductField_isBigO (n : ℕ) (ts : List ShearTerm) :
    shearProductField n ts =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n) := by
  induction ts with
  | nil => exact isBigO_zero _ _
  | cons t ts ih => exact (homogeneousShearField_isBigO t.l t.m t.a n).add ih

/-- At every finite degree at least two, composing explicit canonical shears
adds their leading homogeneous vector fields, with a genuine higher-order
remainder. All maps in this assertion are actual global polynomial maps. -/
theorem shearProduct_jet {n : ℕ} (hn : 2 ≤ n) (ts : List ShearTerm) :
    (fun z => shearProduct n ts z - z - shearProductField n ts z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 1)) := by
  induction ts with
  | nil => simpa only [shearProduct, shearProductField, id_eq, sub_self, Pi.zero_apply,
      sub_zero] using (isBigO_zero (fun z : Plane => ‖z‖ ^ (n + 1)) (𝓝 0) :
        (fun _ : Plane => (0 : Plane)) =O[𝓝 (0 : Plane)] _)
  | cons t ts ih =>
    have hg := homogeneous_jet_linear_bound (by omega : 1 ≤ n) ih
      (shearProductField_isBigO n ts)
    have hd := homogeneous_jet_error ih (shearProductField_isBigO n ts)
    have hq := homogeneousShearField_comp_error t.l t.m t.a hn hg hd
    have hf : (fun z => hamiltonianShear t.l t.m t.a n z - z -
        homogeneousShearField t.l t.m t.a n z)
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 1)) := by
      simpa only [hamiltonianShear, add_sub_cancel_left, sub_self] using
        (isBigO_zero (fun z : Plane => ‖z‖ ^ (n + 1)) (𝓝 0) :
          (fun _ : Plane => (0 : Plane)) =O[𝓝 (0 : Plane)] _)
    have hcomp := homogeneous_jet_composition hf ih (hg.trans_tendsto tendsto_norm_zero) hg hq
    simpa only [shearProduct, Function.comp_apply, shearProductField] using hcomp

def quarticHamiltonianField (a b c d e : ℝ) (z : Plane) : Plane :=
  (b * z.1 ^ 3 + 2 * c * z.1 ^ 2 * z.2 + 3 * d * z.1 * z.2 ^ 2 + 4 * e * z.2 ^ 3,
   -4 * a * z.1 ^ 3 - 3 * b * z.1 ^ 2 * z.2 - 2 * c * z.1 * z.2 ^ 2 - d * z.2 ^ 3)

def quarticShearTerms (a b c d e : ℝ) : List ShearTerm :=
  [⟨1, 0, 4 * (a - c / 6 + (d - b) / 8)⟩,
   ⟨0, 1, 4 * (e - c / 6 - (d - b) / 2)⟩,
   ⟨1, 1, (2 * c + 6 * b - 3 * d) / 6⟩,
   ⟨1, -1, (2 * c - 2 * b - d) / 6⟩,
   ⟨1, 2, (d - b) / 6⟩]

theorem quarticShearTerms_field (a b c d e : ℝ) :
    shearProductField 3 (quarticShearTerms a b c d e) = quarticHamiltonianField a b c d e := by
  funext z
  ext <;> simp [shearProductField, quarticShearTerms, quarticHamiltonianField,
    homogeneousShearField, linearForm2] <;> ring

/-- Every homogeneous quartic Hamiltonian has an explicit analytic canonical
map realizing its cubic vector field. This supplies the next normalization
step without assuming a Hamiltonian flow theorem. -/
theorem quartic_canonical_realization (a b c d e : ℝ) :
    ∃ f g : Plane → Plane,
      (∀ z, AnalyticAt ℝ f z) ∧ (∀ z, AnalyticAt ℝ g z) ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f ∧ f 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm f z) ∧
      (fun z => f z - z - quarticHamiltonianField a b c d e z)
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 4) := by
  let ts := quarticShearTerms a b c d e
  refine ⟨shearProduct 3 ts, shearProductInv 3 ts, analyticAt_shearProduct 3 ts,
    analyticAt_shearProductInv 3 ts, (shearProduct_inverse 3 ts).1,
    (shearProduct_inverse 3 ts).2, shearProduct_zero (by omega) ts,
    shearProduct_preserves_area 3 ts, ?_⟩
  simpa only [ts, quarticShearTerms_field] using shearProduct_jet (by omega : 2 ≤ 3) ts

end HYM034.Foundation.Construction
