import Formal.Blocks
import Formal.Proof.Spectral
import Mathlib.Tactic
namespace HYM072
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]

theorem ground_lower_of_form (T : E →L[ℂ] E) (a : ℝ)
    (h : ∀ x, a*‖x‖^2 ≤ quad T x) : a ≤ ground T := by
  have : Nonempty {x : E // x ≠ 0} := nonempty_subtype.mpr (exists_ne 0)
  apply le_ciInf
  intro x
  change a ≤ quad T x / ‖(x:E)‖^2
  exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr x.2))).mpr (h x)

theorem orthogonal_block_bound (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (T : E →L[ℂ] E) (ht : T.IsSymmetric) (a Γ b δ : ℝ)
    (hδ : 0 ≤ δ) (hΓ : 0 ≤ Γ) (det : b^2 ≤ δ*(Γ+δ))
    (low : ∀ x ∈ K, a*‖x‖^2 ≤ quad T x)
    (high : ∀ y ∈ Kᗮ, (a+Γ)*‖y‖^2 ≤ quad T y)
    (cross : ∀ x ∈ K, ∀ y ∈ Kᗮ, ‖inner ℂ (T x) y‖ ≤ b*‖x‖*‖y‖) :
    a-δ ≤ ground T := by
  apply ground_lower_of_form
  intro z
  let x := K.starProjection z
  let y := z-x
  have hx : x ∈ K := K.starProjection_apply_mem z
  have hy : y ∈ Kᗮ := K.sub_starProjection_mem_orthogonal z
  have hz : x+y=z := by dsimp [x,y]; abel
  have hn := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y (hy x hx)
  have hs : (inner ℂ (T y) x).re = (inner ℂ (T x) y).re := by
    exact (congrArg Complex.re (ht y x)).trans (inner_re_symm (𝕜 := ℂ) y (T x))
  have hq : quad T (x+y) = quad T x + quad T y + 2*(inner ℂ (T x) y).re := by
    simp only [quad,map_add,inner_add_left,inner_add_right,Complex.add_re,hs]
    ring
  have hcross : -(b*‖x‖*‖y‖) ≤ (inner ℂ (T x) y).re :=
    (neg_le_neg (cross x hx y hy)).trans (abs_le.mp (Complex.abs_re_le_norm _)).1
  simp only [← sq] at hn
  rw [← hz,hn,hq]
  linarith only [low x hx,high y hy,hcross,shiftedBlock_nonnegative δ Γ b ‖x‖ ‖y‖ hδ hΓ det]

theorem clamping_budget (w Γ : ℝ) (hw : 0 ≤ w) (hΓ : 0 < Γ) (h : 4*w ≤ Γ) :
    let δ := 2*w^2/Γ
    0 ≤ δ ∧ 0 ≤ Γ-2*w ∧ w^2 ≤ δ*(Γ-2*w+δ) := by
  dsimp only
  have hd : 0 ≤ 2*w^2/Γ := by positivity
  refine ⟨hd,by linarith,?_⟩
  calc
    w^2 = (2*w^2/Γ)*(Γ/2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hd

end HYM072
