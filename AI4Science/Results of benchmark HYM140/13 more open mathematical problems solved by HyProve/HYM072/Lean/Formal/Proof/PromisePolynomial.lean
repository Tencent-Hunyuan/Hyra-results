import Formal.PromisePolynomial
import Mathlib.Tactic
namespace HYM072
open Polynomial

theorem natural_majorant_bound (p : ℚ[X]) (n : ℕ) :
    p.eval (n:ℚ) ≤ (↑((naturalMajorant p).eval n):ℚ) := by
  rw [as_sum_support_C_mul_X_pow p]
  conv_rhs => rw [← as_sum_support_C_mul_X_pow p]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,naturalMajorant,Polynomial.sum,
    eval_monomial,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Nat.le_ceil _)) (by positivity)

theorem integer_values_rational_coeffs (p : ℝ[X])
    (values : ∀ n : ℕ, 0<n → ∃ z : ℤ, p.eval (n:ℝ)=(z:ℝ)) :
    ∃ q : ℚ[X], q.map (Rat.castHom ℝ)=p := by
  classical
  let s := Finset.range (p.natDegree+1)
  let f : ℕ→ℚ := fun i => (values (i+1) (by omega)).choose
  let x : ℕ→ℚ := fun i => (i:ℚ)+1
  let y : ℕ→ℝ := fun i => (i:ℝ)+1
  have yi : Set.InjOn y s := by intro a _ b _ eq; dsimp [y] at eq; exact_mod_cast (add_right_cancel eq)
  have xi : Set.InjOn x s := by intro a _ b _ eq; dsimp [x] at eq; exact_mod_cast (add_right_cancel eq)
  let q := Lagrange.interpolate s x f
  refine ⟨q, Polynomial.eq_of_degrees_lt_of_eval_index_eq s yi
    (Polynomial.degree_map_le.trans_lt (Lagrange.degree_interpolate_lt f xi)) ?_ ?_⟩
  · apply degree_le_natDegree.trans_lt
    change (p.natDegree : WithBot ℕ) < ↑(Finset.range (p.natDegree+1)).card
    rw [Finset.card_range]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  · intro i hi
    have hx : (Rat.castHom ℝ) (x i)=y i := by simp [x,y]
    rw [← hx,eval_map_apply,Lagrange.eval_interpolate_at_node f xi hi,hx]
    have h := (values (i+1) (by omega)).choose_spec
    simpa [y,f] using h.symm
end HYM072
