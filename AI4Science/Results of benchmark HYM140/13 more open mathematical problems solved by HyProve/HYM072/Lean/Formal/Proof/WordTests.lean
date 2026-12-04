import Formal.WordTests
import Formal.Proof.RatioExpressions
import Formal.Proof.ThresholdMachine
import Mathlib.Tactic
namespace HYM072.BitArithmetic
open Encoding Polynomial

theorem digits_eval (e : WordExpr I) (s : I → Bits) : value (e.digits s)=e.eval (fun i => value (s i)) := by
  induction e with
  | constant | input => rfl
  | bin op a b ha hb => simp only [WordExpr.digits,WordExpr.eval,(kernel_value_and_size ..).1,ha,hb]

theorem numeral_eval (n : ℕ) (x : I → ℕ) : (WordExpr.numeral n).eval x=n := by
  simp [WordExpr.numeral,WordExpr.eval,word_value_unpack,unpack_payload]

theorem polynomial_word (P : Polynomial ℕ) (i : I) : ∃ e : WordExpr I,∀ x,e.eval x=P.eval (x i) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp; obtain ⟨b,hb⟩ := hq
    exact ⟨.bin .add a b,fun x => by simp [WordExpr.eval,Operation.apply,ha,hb,eval_add]⟩
  | monomial k c =>
    have pow (j : ℕ) (x : I → ℕ) : ((WordExpr.input i).power j).eval x=(x i)^j := by
      induction j with
      | zero => simp [WordExpr.power,numeral_eval]
      | succ j ih => simp [WordExpr.power,WordExpr.eval,Operation.apply,ih,pow_succ]
    exact ⟨.bin .mul (.numeral c) ((WordExpr.input i).power k),fun x => by simp [WordExpr.eval,Operation.apply,numeral_eval,pow,eval_monomial]⟩

theorem rational_polynomial_words (Q : Polynomial ℚ) (hq : nonnegativeCoeffs Q) (i : I) :
    ∃ (n : WordExpr I) (d : ℕ),0<d ∧ ∀ x,(rationalExpr n d).eval x=Q.eval (x i:ℚ) := by
  obtain ⟨d,P,hd,eq⟩ := WordWriter.clear_threshold_denominators Q hq
  obtain ⟨n,rep⟩ := polynomial_word P i
  refine ⟨n,d,hd,fun x => ?_⟩
  simp only [rationalExpr,RatioExpr.eval,numeral_eval,rep,Nat.cast_zero,sub_zero,eq]
  field_simp

theorem and_word_eval (a b : WordExpr I) (x : I → ℕ) (p q : Bool) (ha : a.eval x=p.toNat) (hb : b.eval x=q.toNat) :
    (andWord a b).eval x=(p && q).toNat := by cases p <;> cases q <;> simp [andWord,WordExpr.eval,Operation.apply,numeral_eval,ha,hb]

theorem comparison_digits (a b : WordExpr I) (s : I → Bits) (t : Bool)
    (ht : (WordExpr.bin .lt a b).eval (fun i => value (s i))=t.toNat) : (WordExpr.bin .lt a b).digits s=[t] := by
  have form : ∃ k,(WordExpr.bin .lt a b).digits s=[k] := ⟨_,rfl⟩
  obtain ⟨k,eq⟩ := form
  have n := (digits_eval (.bin .lt a b) s).trans ht
  rw [eq] at n ⊢; cases t <;> cases k <;> simp_all [value]

theorem nonnegative_test_value (a : RatioExpr I) (x : I → ℕ) (d : 0<a.den.eval x) :
    (nonnegativeTest a).eval x=(decide (0≤a.eval x)).toNat := by
  have pos : (0:ℚ)<a.den.eval x := by exact_mod_cast d
  have eq : 0≤a.eval x ↔ a.neg.eval x≤a.pos.eval x := by
    simp [RatioExpr.eval,le_div_iff₀ pos]
  simp [nonnegativeTest,WordExpr.eval,Operation.apply,numeral_eval,eq,Nat.lt_succ_iff]

theorem positive_test_value (a : RatioExpr I) (x : I → ℕ) (d : 0<a.den.eval x) :
    (positiveTest a).eval x=(decide (0<a.eval x)).toNat := by
  have pos : (0:ℚ)<a.den.eval x := by exact_mod_cast d
  have eq : 0<a.eval x ↔ a.neg.eval x<a.pos.eval x := by simp [RatioExpr.eval,div_pos_iff_of_pos_right pos]
  simp [positiveTest,WordExpr.eval,Operation.apply,eq]

theorem le_test_value (a b : RatioExpr I) (x : I → ℕ) (ha : 0<a.den.eval x) (hb : 0<b.den.eval x) :
    (lessEqualTest a b).eval x=(decide (a.eval x≤b.eval x)).toNat := by
  have pos : 0<(b.add a.swap).den.eval x := Nat.mul_pos hb ha
  rw [lessEqualTest,nonnegative_test_value _ _ pos,ratio_expression_addition b a.swap x hb ha,ratio_expression_negation]
  simp [←sub_eq_add_neg]

end HYM072.BitArithmetic
