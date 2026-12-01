import HYM080.Coordinates
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Recover the full spatial Hessian and its parameter estimates from the
derivatives of the first-order components in the physical coordinate axes. -/

noncomputable section
open Set
open scoped BigOperators ContDiff Topology
namespace HYM080

variable {n : ℕ}

def spatialCoordinate : Option (Fin n) → PhysicalSpace n → ℝ
  | none, x => x.2
  | some i, x => x.1 i

/-- `PhysicalSpace` uses the product norm, so each physical coordinate has norm at most one. -/
theorem norm_spatialCoordinate_le (i : Option (Fin n)) (x : PhysicalSpace n) :
    ‖spatialCoordinate i x‖ ≤ ‖x‖ := by
  cases i with
  | none => exact norm_snd_le x
  | some j => exact (PiLp.norm_apply_le x.1 j).trans (norm_fst_le x)

theorem spatialAxis_decomposition (x : PhysicalSpace n) :
    ∑ i : Option (Fin n), spatialCoordinate i x • spatialAxis i = x := by
  have horiz : ∑ i : Fin n, x.1 i • PiLp.single 2 i (1 : ℝ) = x.1 := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x.1
  apply Prod.ext
  · simpa [Fintype.sum_option, Prod.fst_sum, spatialCoordinate, spatialAxis] using horiz
  · simp [Fintype.sum_option, Prod.snd_sum, spatialCoordinate, spatialAxis]

private theorem expand_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : PhysicalSpace n →L[ℝ] E) (v : PhysicalSpace n) :
    D v = ∑ i : Option (Fin n), spatialCoordinate i v • D (spatialAxis i) := by
  calc
    D v = D (∑ i : Option (Fin n), spatialCoordinate i v • spatialAxis i) :=
      congrArg D (spatialAxis_decomposition v).symm
    _ = _ := by simp

/-- C¹ regularity of the directional derivative in each physical axis gives C². -/
theorem contDiff_two_of_spatialAxis {v : PhysicalSpace n → ℝ} (hv : ContDiff ℝ 1 v)
    (hdir : ∀ i : Option (Fin n), ContDiff ℝ 1 (fun y => fderiv ℝ v y (spatialAxis i))) :
    ContDiff ℝ 2 v := by
  change ContDiff ℝ ((1 : ℕ∞ω) + 1) v
  refine contDiff_succ_iff_fderiv_apply.mpr ⟨hv.differentiable one_ne_zero, by simp, ?_⟩
  intro w
  have h := ContDiff.sum (s := Finset.univ) (fun (i : Option (Fin n)) _ =>
    (hdir i).const_smul (spatialCoordinate i w))
  convert h using 1
  funext x
  exact expand_linear (fderiv ℝ v x) w

/-- A row of the Hessian is the derivative of the corresponding gradient component. -/
theorem spatialHessian_apply_axis {v : PhysicalSpace n → ℝ} (hv : ContDiff ℝ 2 v)
    (x a : PhysicalSpace n) (i : Option (Fin n)) :
    fderiv ℝ (fderiv ℝ v) x a (spatialAxis i) =
      fderiv ℝ (fun y => fderiv ℝ v y (spatialAxis i)) x a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) v from hv)).2.2.differentiable
      one_ne_zero x
  simpa using congrArg (fun L : PhysicalSpace n →L[ℝ] ℝ => L a)
    (fderiv_clm_apply hd (differentiableAt_const (c := spatialAxis i) (x := x))).symm

/-- Pointwise continuity on finite-dimensional operator spaces reduces to
finitely many second directions, also at the endpoints of a closed time strip. -/
theorem continuousOn_spatialHessian {α : Type*} [TopologicalSpace α]
    {u : α → PhysicalSpace n → ℝ} {S : Set (α × PhysicalSpace n)}
    (hc : ∀ w ∈ S, ContDiff ℝ 2 (u w.1))
    (hrows : ∀ i : Option (Fin n), ContinuousOn (fun w : α × PhysicalSpace n =>
      fderiv ℝ (fun y => fderiv ℝ (u w.1) y (spatialAxis i)) w.2) S) :
    ContinuousOn (fun w : α × PhysicalSpace n => fderiv ℝ (fderiv ℝ (u w.1)) w.2) S := by
  apply continuousOn_clm_apply.mpr
  intro a
  apply continuousOn_clm_apply.mpr
  intro b
  have h := continuousOn_finsetSum (s := Finset.univ) (fun (i : Option (Fin n)) _ =>
    ((hrows i).clm_apply (g := fun _ => a) continuousOn_const).const_smul (spatialCoordinate i b))
  apply h.congr
  intro w hw
  calc
    fderiv ℝ (fderiv ℝ (u w.1)) w.2 a b =
        ∑ i : Option (Fin n), spatialCoordinate i b •
          fderiv ℝ (fderiv ℝ (u w.1)) w.2 a (spatialAxis i) :=
      expand_linear (fderiv ℝ (fderiv ℝ (u w.1)) w.2 a) b
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [spatialHessian_apply_axis (hc w hw)]
      rfl

theorem continuousAt_spatialHessian {u : ℝ → PhysicalSpace n → ℝ}
    (hc : ∀ t : ℝ, 0 < t → ContDiff ℝ 2 (u t))
    (hrows : ∀ i : Option (Fin n), ∀ w : ℝ × PhysicalSpace n, 0 < w.1 →
      ContinuousAt (fun x : ℝ × PhysicalSpace n =>
        fderiv ℝ (fun y => fderiv ℝ (u x.1) y (spatialAxis i)) x.2) w)
    {w : ℝ × PhysicalSpace n} (hw : 0 < w.1) :
    ContinuousAt (fun x : ℝ × PhysicalSpace n => fderiv ℝ (fderiv ℝ (u x.1)) x.2) w := by
  let S : Set (ℝ × PhysicalSpace n) := {x | 0 < x.1}
  have hOpen : IsOpen S := isOpen_lt continuous_const continuous_fst
  have h := continuousOn_spatialHessian (S := S) (fun x hx => hc x.1 hx)
    (fun i x hx => (hrows i x hx).continuousWithinAt)
  exact h.continuousAt (hOpen.mem_nhds hw)

/-- The operator norm may be bounded explicitly by the sum of row norms. -/
theorem norm_spatialHessian_le_sum {v : PhysicalSpace n → ℝ} (hv : ContDiff ℝ 2 v)
    (x : PhysicalSpace n) :
    ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ ∑ i : Option (Fin n),
      ‖fderiv ℝ (fun y => fderiv ℝ v y (spatialAxis i)) x‖ := by
  let D (i : Option (Fin n)) := fderiv ℝ (fun y => fderiv ℝ v y (spatialAxis i)) x
  let B := ∑ i : Option (Fin n), ‖D i‖
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => norm_nonneg (D i))
  apply (fderiv ℝ (fderiv ℝ v) x).opNorm_le_bound hB
  intro a
  apply (fderiv ℝ (fderiv ℝ v) x a).opNorm_le_bound (mul_nonneg hB (norm_nonneg a))
  intro b
  rw [expand_linear (fderiv ℝ (fderiv ℝ v) x a) b]
  calc
    ‖∑ i : Option (Fin n), spatialCoordinate i b •
      fderiv ℝ (fderiv ℝ v) x a (spatialAxis i)‖ ≤
      ∑ i : Option (Fin n), ‖spatialCoordinate i b •
        fderiv ℝ (fderiv ℝ v) x a (spatialAxis i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Option (Fin n), ‖D i‖ * ‖a‖ * ‖b‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, spatialHessian_apply_axis hv x a i]
      exact (mul_le_mul (norm_spatialCoordinate_le i b) ((D i).le_opNorm a)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = B * ‖a‖ * ‖b‖ := by simp only [B, Finset.sum_mul]

theorem spatialHessian_uniformBound {v : PhysicalSpace n → ℝ} (hv : ContDiff ℝ 2 v)
    (hrows : ∀ i : Option (Fin n), ∃ B : ℝ, ∀ x : PhysicalSpace n,
      ‖fderiv ℝ (fun y => fderiv ℝ v y (spatialAxis i)) x‖ ≤ B) :
    ∃ B : ℝ, ∀ x : PhysicalSpace n, ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ B := by
  choose B hB using hrows
  exact ⟨∑ i, B i, fun x => (norm_spatialHessian_le_sum hv x).trans
    (Finset.sum_le_sum fun i _ => hB i x)⟩

end HYM080
