import Formal.ChainTheorem
import Formal.Proof.ComplexFibre
import Formal.Proof.ChainEnergy
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp
open scoped Matrix.Norms.L2Operator

private theorem complex_unit_rep (L : ℝ) (hL : 100 ≤ L) (p r : Bool) :
    ∃ v : Mediator, ‖v‖=1 ∧ ‖v-basis00‖ ≤ 24/L ∧ IsFibreGround L p r (complexVector v) := by
  let A := rawFibre L (bitValue p) (bitValue r)
  let d := etaU L*(2*bitValue p-1)+etaV L*(2*bitValue r-1)
  have ha := raw_fibre_symmetric L (bitValue p) (bitValue r)
  have hh : (A.map Complex.ofRealHom).IsHermitian := by
    ext i j
    change starRingEnd ℂ (A j i : ℂ) = (A i j : ℂ)
    rw [Complex.conj_ofReal]; exact congrArg Complex.ofReal (ha.apply i j)
  obtain ⟨v,hv,hpos,he,hd⟩ := fibre_unit_vector L hL p r
  refine ⟨v,hv,hd,(complex_vector_norm v).trans hv,⟨hpos,rfl⟩,?_⟩
  have hv' : A.map Complex.ofRealHom *ᵥ ofLp (complexVector v) =
      (realMinimum A:ℂ) • ofLp (complexVector v) := by
    ext i
    simpa [complexVector,mulVec,dotProduct,Complex.ofReal_sum] using
      congrArg Complex.ofReal (congrFun he i)
  change (A.map Complex.ofRealHom - d • 1) *ᵥ _ = _ 
  rw [fibreMatrix,matrixGround_sub_scalar _ hh,complexification_ground _ ha,sub_mulVec,
    smul_mulVec,one_mulVec,hv',Complex.ofReal_sub,sub_smul]
  rfl

private theorem complex_rep_inner (x y : Mediator) :
    inner ℂ (complexVector x) (complexVector y) = ((inner ℝ x y : ℝ):ℂ) := by
  simp [complexVector,PiLp.inner_apply,RCLike.inner_apply,Complex.ofReal_sum]

private theorem complex_rep_dist (x y : Mediator) :
    ‖complexVector x - complexVector y‖ = ‖x-y‖ := by
  rw [← complex_vector_norm (x-y)]; congr 1; ext i
  exact (Complex.ofReal_sub _ _).symm

/-- Lemma 3.5, with explicit constants and all pairs of fibre labels. -/
theorem lemma_three_five (L : ℝ) (hL : 100 ≤ L) :
    ‖effectiveChain L-idealChain L‖ ≤ 80000/L^4 ∧
    (∀ p r (E : ℝ) (w : Fin 4 → ℂ), w ≠ 0 → fibreMatrix L p r *ᵥ w = (E:ℂ) • w →
      E ≠ matrixGround (fibreMatrix L p r) → matrixGround (fibreMatrix L p r)+L ≤ E) ∧
    ∃ ψ : Bool → Bool → CMediator,
      (∀ p r, IsFibreGround L p r (ψ p r) ∧ ∀ w, IsFibreGround L p r w → w=ψ p r) ∧
      ∀ p r q s, ∃ a : ℝ, inner ℂ (ψ q s) (ψ p r) = (a:ℂ) ∧
        0 ≤ 1-a ∧ 1-a ≤ 1152/L^2 ∧ ‖(Submodule.span ℂ {ψ q s})ᗮ.starProjection (ψ p r)‖ ≤ 48/L := by
  choose v unit near ground using complex_unit_rep L hL
  refine ⟨effective_chain_norm L hL,physical_fibre_gap L hL,fun p r => complexVector (v p r),?_,?_⟩
  · intro p r; refine ⟨ground p r,?_⟩
    intro w hw
    exact (physical_ground_phase_unique L hL p r).unique hw (ground p r)
  · intro p r q s
    have h := fibre_overlap_leakage L hL (v q s) (v p r) (unit q s) (unit p r) (near q s) (near p r)
    refine ⟨_,complex_rep_inner _ _,h.1,h.2.1,?_⟩
    let U := (Submodule.span ℂ {complexVector (v q s)})ᗮ
    have hp := U.norm_starProjection_apply_le (complexVector (v p r)-complexVector (v q s))
    rw [map_sub,Submodule.starProjection_orthogonalComplement_singleton_eq_zero,sub_zero,
      complex_rep_dist] at hp
    have ht := dist_triangle (v p r) basis00 (v q s)
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev basis00 (v q s)] at ht
    exact hp.trans (ht.trans ((add_le_add (near p r) (near q s)).trans_eq (by ring)))
end HYM072
