module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! An affine contraction with a bounded low-to-high triangular block. The
large factor L undoes the rescaling of the high component before evaluating
the operator, so the resulting fixed point solves the unscaled equations. -/

public section
namespace HYM092.Cylinder

private lemma norm_translated_sub {X : Type*} [NormedAddCommGroup X] (c u v : X) :
    ‖(c-u) - (c-v)‖ = ‖u-v‖ := by
  rw [show (c-u) - (c-v) = -(u-v) by abel, norm_neg]

theorem weightedAffineFixedPoint
    {X Y : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (P : X → Y → X) (Q : X → Y → Y) (p : X) (q : Y)
    {L δ K : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (smallP : δ * (1+L) ≤ 1/2) (smallQ : L⁻¹ * K + δ ≤ 1/2)
    (boundP : ∀ x y u v, ‖P x u - P y v‖ ≤ δ*(‖x-y‖+‖u-v‖))
    (boundQ : ∀ x y u v, ‖Q x u - Q y v‖ ≤ K*‖x-y‖+δ*‖u-v‖) :
    ∃ x : X, ∃ u : Y, x = p - P x u ∧ u = q - Q x u := by
  let F : X × Y → X × Y := fun z =>
    (p - P z.1 (L • z.2), L⁻¹ • (q - Q z.1 (L • z.2)))
  have hF : ContractingWith (1/2 : NNReal) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    rw [dist_eq_norm, dist_eq_norm]
    have h₁ : ‖z.1-w.1‖ ≤ ‖z-w‖ := le_max_left _ _
    have h₂ : ‖z.2-w.2‖ ≤ ‖z-w‖ := le_max_right _ _
    have hsc : ‖L • z.2 - L • w.2‖ = L * ‖z.2-w.2‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    have hsc' : ‖L • z.2 - L • w.2‖ ≤ L * ‖z-w‖ :=
      hsc.le.trans (mul_le_mul_of_nonneg_left h₂ hL.le)
    simp only [F, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_le_iff,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    constructor
    · rw [norm_translated_sub]
      calc
        _ ≤ δ*(‖z.1-w.1‖+‖L • z.2 - L • w.2‖) := boundP .. 
        _ ≤ δ*(‖z-w‖+L*‖z-w‖) := mul_le_mul_of_nonneg_left (add_le_add h₁ hsc') hδ
        _ = (δ*(1+L))*‖z-w‖ := by ring
        _ ≤ (1/2)*‖z-w‖ := mul_le_mul_of_nonneg_right smallP (norm_nonneg _)
    · rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL),
        norm_translated_sub]
      calc
        _ ≤ L⁻¹ * (K*‖z.1-w.1‖+δ*‖L • z.2 - L • w.2‖) :=
          mul_le_mul_of_nonneg_left (boundQ ..) (inv_nonneg.mpr hL.le)
        _ ≤ L⁻¹ * (K*‖z-w‖+δ*(L*‖z-w‖)) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left h₁ hK)
              (mul_le_mul_of_nonneg_left hsc' hδ)) (inv_nonneg.mpr hL.le)
        _ = (L⁻¹*K+δ)*‖z-w‖ := by
          calc
            _ = (L⁻¹*K + δ*(L⁻¹*L))*‖z-w‖ := by ring
            _ = _ := by rw [inv_mul_cancel₀ hL.ne', mul_one]
        _ ≤ (1/2)*‖z-w‖ := mul_le_mul_of_nonneg_right smallQ (norm_nonneg _)
  let z := ContractingWith.fixedPoint F hF
  have hz : F z = z := hF.fixedPoint_isFixedPt
  refine ⟨z.1, L • z.2, (congrArg Prod.fst hz).symm, ?_⟩
  have hz₂ : L⁻¹ • (q - Q z.1 (L • z.2)) = z.2 := congrArg Prod.snd hz
  calc
    L • z.2 = L • (L⁻¹ • (q - Q z.1 (L • z.2))) := congrArg (fun v : Y => L • v) hz₂.symm
    _ = q - Q z.1 (L • z.2) := by rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]

end HYM092.Cylinder
