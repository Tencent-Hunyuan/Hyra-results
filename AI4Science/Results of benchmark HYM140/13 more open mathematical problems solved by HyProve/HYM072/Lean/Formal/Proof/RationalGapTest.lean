import Formal.RationalGapTest
import Formal.Proof.WordExpression
import Formal.Proof.Encoding
import Mathlib.Tactic
namespace HYM072
namespace BitArithmetic
open Encoding StackProgram

theorem word_value_unpack (w : List Bool) : value w=unpack w.reverse := by
  simp only [unpack,List.reverse_reverse]
  induction w with
  | nil => rfl
  | cons b w ih => simp only [value,List.map_cons,Nat.ofDigits_cons,ih]

private theorem encoded (n : ℕ) : value (payload n).reverse=n := by
  rw [word_value_unpack,List.reverse_reverse,unpack_payload]

theorem gap_value (a b : Fraction) (p d : ℕ) :
    gapTest.eval (fun i => value (gapInput a b p d i)) =
      (decide ((d:ℚ)≤p*(b.value-a.value))).toNat := by
  obtain ⟨sa,na,da,ha⟩ := a; obtain ⟨sb,nb,db,hb⟩ := b
  have da' : (0:ℚ)<da := by exact_mod_cast ha
  have db' : (0:ℚ)<db := by exact_mod_cast hb
  let P := nb*da*(!sb).toNat+na*db*sa.toNat
  let M := na*db*(!sa).toNat+nb*da*sb.toNat
  let lhs := d*(da*db)+p*M
  let rhs := p*P
  have one (x : Bool) : value [x]=x.toNat := by cases x <;> rfl
  have invert (x : Bool) : (Operation.lt.apply x.toNat (value [true]))=(!x).toNat := by cases x <;> rfl
  have le (u v : ℕ) : Operation.lt.apply (Operation.lt.apply u v) (value [true])=(decide (v≤u)).toNat := by
    by_cases h : u<v
    · simp [Operation.apply,value,h,not_le.mpr h]
    · simp [Operation.apply,value,h,not_lt.mp h]
  have calcBits : gapTest.eval (fun i => value (gapInput ⟨sa,na,da,ha⟩ ⟨sb,nb,db,hb⟩ p d i))=(decide (lhs≤rhs)).toNat := by
    simp only [gapTest,WordExpr.eval,gapInput,encoded,one]
    have neg (b : Bool) : Operation.lt.apply b.toNat true.toNat=(!b).toNat := invert b
    simp only [neg]
    exact le rhs lhs
  rw [calcBits]
  apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [← Nat.cast_le (α:=ℚ) (m:=lhs) (n:=rhs)]
  cases sa <;> cases sb <;>
    simp only [lhs,rhs,P,M,Fraction.value,Bool.false_eq_true,Bool.true_eq,Bool.not_false,Bool.not_true,
      Bool.toNat_false,Bool.toNat_true,ite_true,ite_false,Nat.cast_add,Nat.cast_mul,Nat.cast_zero,Nat.cast_one]
  all_goals field_simp [da'.ne',db'.ne'] <;> constructor <;> intro h <;> nlinarith only [h]

theorem rational_gap_test_execution (a b : Fraction) (p d : ℕ) (out : List Bool) (L : ℕ)
    (budget : ∀ i,(gapInput a b p d i).length≤L) :
    ∃ answer : List Bool, value answer=(decide ((d:ℚ)≤p*(b.value-a.value))).toNat ∧
      answer.length≤gapTest.bounds.1.eval L ∧
      Within gapTest.program ⟨packBit none,bank (gapInput a b p d) out⟩ (gapTest.bounds.2.eval L)
        ⟨packBit none,bank (gapInput a b p d) (answer++out)⟩ := by
  have cert := word_expression_correct gapTest (gapInput a b p d) L budget out
  exact ⟨_,cert.1.trans (gap_value a b p d),cert.2⟩

end BitArithmetic
end HYM072
