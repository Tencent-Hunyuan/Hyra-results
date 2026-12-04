import Formal.FibreProduct
import Formal.Proof.Vectors
import Mathlib.Tactic
namespace HYM072
open WithLp
variable {M : ℕ}

theorem mediator_product_inner (v w : Fin M → Mediator) :
    inner ℝ (mediatorProduct v) (mediatorProduct w) = ∏ i, inner ℝ (v i) (w i) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, mediatorProduct, ofLp_toLp]
  simpa [Finset.prod_mul_distrib] using
    (Fintype.prod_sum fun (i : Fin M) (a : Fin 4) => w i a * v i a).symm

theorem mediator_product_unit (v : Fin M → Mediator) (h : ∀ i, ‖v i‖ = 1) :
    ‖mediatorProduct v‖ = 1 := by
  have eq := mediator_product_inner v v
  simp_rw [real_inner_self_eq_norm_sq] at eq
  simp [h] at eq
  rcases eq with h | h <;> linarith [norm_nonneg (mediatorProduct v)]

private theorem product_loss {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ)
    (h : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    0 ≤ ∏ i ∈ s, v i ∧ 1-(∏ i ∈ s, v i) ≤ ∑ i ∈ s, (1-v i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    refine ⟨mul_nonneg (h i).1 ih.1, ?_⟩
    have hle := Finset.prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2) (s := s)
    nlinarith [mul_nonneg (sub_nonneg.mpr (h i).2) (sub_nonneg.mpr hle),ih.2]

theorem mediator_product_leakage (L : ℝ) (hL : 100 ≤ L) (s : Finset (Fin M))
    (v w : Fin M → Mediator) (hv : ∀ i, ‖v i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (dv : ∀ i, ‖v i-basis00‖ ≤ 24/L) (dw : ∀ i, ‖w i-basis00‖ ≤ 24/L)
    (outside : ∀ i ∉ s, v i = w i) :
    let x := mediatorProduct v
    let y := mediatorProduct w
    0 ≤ 1-inner ℝ x y ∧ 1-inner ℝ x y ≤ 1152*s.card/L^2 ∧
      ‖(Submodule.span ℝ {y})ᗮ.starProjection x‖ ≤ 48*s.card/L := by
  dsimp only
  let f := fun i => inner ℝ (v i) (w i)
  have he i := fibre_overlap_leakage L hL (v i) (w i) (hv i) (hw i) (dv i) (dw i)
  have hl : 1152/L^2 ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < L^2)).mpr
    nlinarith [sq_nonneg (L-100)]
  have range (i) : 0 ≤ f i ∧ f i ≤ 1 := by
    dsimp [f]; constructor <;> linarith [(he i).1,(he i).2.1]
  have rest : (∏ i, f i) = ∏ i ∈ s, f i := by
    symm
    apply Finset.prod_subset (Finset.subset_univ s)
    intro i _ hi
    simp [f,outside i hi,real_inner_self_eq_norm_sq,hw]
  have defic : 1-(∏ i, f i) ≤ 1152*s.card/L^2 := by
    rw [rest]
    refine (product_loss s f range).2.trans ?_
    calc
      _ ≤ ∑ _i ∈ s, 1152/L^2 := Finset.sum_le_sum fun i _ => (he i).2.1
      _ = _ := by simp; ring
  have nonneg : 0 ≤ 1-∏ i, f i := sub_nonneg.mpr
    (Finset.prod_le_one₀ (fun i _ => (range i).1) fun i _ => (range i).2)
  have hv' := mediator_product_unit v hv
  have hw' := mediator_product_unit w hw
  have sq := norm_sub_sq_real (mediatorProduct v) (mediatorProduct w)
  rw [hv',hw',mediator_product_inner] at sq
  change _ = 1^2 - 2*(∏ i, f i) + 1^2 at sq
  have dist : ‖mediatorProduct v-mediatorProduct w‖ ≤ 48*s.card/L := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hn : (s.card : ℝ) ≤ (s.card : ℝ)^2 := by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    have hb : 2*(1152*s.card/L^2) ≤ (48*s.card/L)^2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
      nlinarith
    linarith
  rw [mediator_product_inner]
  refine ⟨nonneg,defic,?_⟩
  have hp := (Submodule.span ℝ {mediatorProduct w})ᗮ.norm_starProjection_apply_le
    (mediatorProduct v-mediatorProduct w)
  rw [map_sub, Submodule.starProjection_orthogonalComplement_singleton_eq_zero, sub_zero] at hp
  exact hp.trans dist
end HYM072
