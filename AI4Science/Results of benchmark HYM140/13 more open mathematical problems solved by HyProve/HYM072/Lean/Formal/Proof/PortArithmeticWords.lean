import Formal.PortArithmeticWords
import Formal.Proof.WordTests
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.BitArithmetic
open Encoding Polynomial

theorem reciprocal_words (a : RatioExpr I) (v : I → ℕ) (hd : 0<a.den.eval v) :
    0<a.reciprocal.den.eval v ∧ a.reciprocal.eval v=(a.eval v)⁻¹ := by
  let p := a.pos.eval v
  let n := a.neg.eval v
  let d := a.den.eval v
  let k := (p-n)+(n-p)
  have b : (WordExpr.numeral 1).eval v=1 := numeral_eval _ _
  change 0<k+(decide (k<(WordExpr.numeral 1).eval v)).toNat ∧
    ((↑(d*(decide (n<p)).toNat):ℚ)-↑(d*(decide (p<n)).toNat))/↑(k+(decide (k<(WordExpr.numeral 1).eval v)).toNat)=(((p:ℚ)-n)/d)⁻¹
  rw [b]
  obtain lt|eq|gt := lt_trichotomy p n
  · have ek : k=n-p := by dsimp [k]; omega
    have pos : 0<n-p := by omega
    simp [ek,lt,not_lt.mpr lt.le,Nat.not_lt.mpr pos,Nat.cast_sub lt.le,inv_div]; have lq : (p:ℚ)<n := by exact_mod_cast lt
    field_simp [sub_ne_zero.mpr lq.ne,sub_ne_zero.mpr lq.ne']; ring
  · simp [k,eq]
  · have ek : k=p-n := by dsimp [k]; omega
    have pos : 0<p-n := by omega
    simp [ek,gt,not_lt.mpr gt.le,Nat.not_lt.mpr pos,Nat.cast_sub gt.le,inv_div]

theorem ceiling_words (a : RatioExpr I) (v : I → ℕ) (hd : 0<a.den.eval v) :
    a.ceilWord.eval v=⌈a.eval v⌉₊ := by
  let p := a.pos.eval v; let n := a.neg.eval v; let d := a.den.eval v
  have dq : (0:ℚ)<d := by exact_mod_cast hd
  change ((p-n)+d-(WordExpr.numeral 1).eval v)/d=⌈((p:ℚ)-n)/d⌉₊
  rw [numeral_eval]
  apply eq_of_forall_ge_iff; intro k
  rw [Nat.ceil_le,div_le_iff₀ dq,Nat.div_le_iff_le_mul_add_pred hd]
  rw [sub_le_iff_le_add]
  norm_cast
  change p-n+d-1≤d*k+(d-1) ↔ p≤k*d+n
  rw [Nat.mul_comm d k]; have : 0<d := hd; omega

theorem compiled_rational_formula (inputs : Fin 8 → RatioExpr I) (v : I → ℕ)
    (den : ∀ i,0<(inputs i).den.eval v) (a : OffsetFormula) :
    0<(formulaWords inputs a).den.eval v ∧ (formulaWords inputs a).eval v=a.value (fun i => (inputs i).eval v) := by
  induction a with
  | input i => exact ⟨den i,rfl⟩
  | const k => exact ⟨by change 0<(WordExpr.numeral 1).eval v; rw [numeral_eval]; decide,
      (ratio_expression_natural _ _).trans (by rw [numeral_eval]; rfl)⟩
  | neg a ih => exact ⟨ih.1,(ratio_expression_negation _ _).trans (by rw [ih.2]; rfl)⟩
  | inv a ih =>
    obtain ⟨pos,val⟩ := reciprocal_words _ _ ih.1
    exact ⟨pos,val.trans (by rw [ih.2]; rfl)⟩
  | add a b ha hb =>
    exact ⟨Nat.mul_pos ha.1 hb.1,(ratio_expression_addition _ _ _ ha.1 hb.1).trans (by rw [ha.2,hb.2]; rfl)⟩
  | mul a b ha hb =>
    exact ⟨Nat.mul_pos ha.1 hb.1,(ratio_expression_product _ _ _).trans (by rw [ha.2,hb.2]; rfl)⟩

end HYM072.BitArithmetic
