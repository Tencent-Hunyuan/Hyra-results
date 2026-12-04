import Formal.SourceGap
import Formal.Proof.RationalGapTest
import Formal.Proof.ThresholdMachine
import Mathlib.Tactic
namespace HYM072
namespace BitArithmetic
open Encoding StackProgram Polynomial

private theorem eval_numeral (n : ℕ) (x : I → ℕ) : (WordExpr.numeral n).eval x=n := by
  simp [WordExpr.numeral,WordExpr.eval,word_value_unpack,unpack_payload]
private theorem eval_pow (e : WordExpr I) (k : ℕ) (x : I → ℕ) : (e.power k).eval x=(e.eval x)^k := by
  induction k with
  | zero => simpa [WordExpr.power] using eval_numeral 1 x
  | succ k ih => simp [WordExpr.power,WordExpr.eval,Operation.apply,ih,pow_succ]
private theorem substitute_eval (a : I → WordExpr J) (e : WordExpr I) (x : J → ℕ) :
    (e.substitute a).eval x=e.eval (fun i => (a i).eval x) := by
  induction e <;> simp_all [WordExpr.substitute,WordExpr.eval]

private theorem polynomial_expr (P : Polynomial ℕ) : ∃ C : WordExpr SourcePort, ∀ x,C.eval x=P.eval (x .size) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp; obtain ⟨b,hb⟩ := hq
    exact ⟨.bin .add a b,fun x => by simp [WordExpr.eval,Operation.apply,ha,hb,eval_add]⟩
  | monomial k v =>
    exact ⟨.bin .mul (.numeral v) ((WordExpr.input .size).power k),fun x => by
      simp [WordExpr.eval,eval_numeral,eval_pow,Operation.apply,eval_monomial]⟩

theorem fixed_source_gap_program (Q : Polynomial ℚ) (hq : nonnegativeCoeffs Q) :
    ∃ e : WordExpr SourcePort, ∀ (a b : Fraction) (size out : Bits) (L : ℕ),
      (∀ i,(sourceWords a b size i).length≤L) →
      Within e.program ⟨packBit none,bank (sourceWords a b size) out⟩ (e.bounds.2.eval L)
        ⟨packBit none,bank (sourceWords a b size) (decide (1≤Q.eval (value size:ℚ)*(b.value-a.value))::out)⟩ := by
  obtain ⟨d,P,positive,cleared⟩ := WordWriter.clear_threshold_denominators Q hq
  obtain ⟨C,poly⟩ := polynomial_expr P
  let e := gapTest.substitute (gapArguments C d)
  refine ⟨e,?_⟩; intro a b size out L budget
  let x := sourceWords a b size
  let n := value size
  have args (i : GapPort) : (gapArguments C d i).eval (fun i => value (x i))=value (gapInput a b (P.eval n) d i) := by
    cases i <;> first | rfl | simp [gapArguments,poly,gapInput,x,n,sourceWords,eval_numeral,word_value_unpack,unpack_payload]
  have val := word_expression_correct e x L budget out
  have numeric := val.1
  rw [show e=gapTest.substitute (gapArguments C d) by rfl,substitute_eval,funext args,gap_value] at numeric
  have equiv : ((d:ℚ)≤(P.eval n : ℕ)*(b.value-a.value)) ↔ 1≤Q.eval (n:ℚ)*(b.value-a.value) := by
    rw [cleared, mul_assoc]
    simpa only [mul_one] using (mul_le_mul_iff_of_pos_left (by exact_mod_cast positive : (0:ℚ)<d) :
      (d:ℚ)*1≤d*(Q.eval (n:ℚ)*(b.value-a.value)) ↔ _)
  have shape : ∃ bit : Bool, e.digits x=[bit] := ⟨_,rfl⟩
  obtain ⟨bit,hbit⟩ := shape
  change value (e.digits x)=_ at numeric
  rw [hbit] at numeric
  have bitval : bit=decide (1≤Q.eval (n:ℚ)*(b.value-a.value)) := by
    have same : bit.toNat=(decide (1≤Q.eval (n:ℚ)*(b.value-a.value))).toNat := by simpa [value,equiv] using numeric
    cases bit <;> cases bval : decide (1≤Q.eval (n:ℚ)*(b.value-a.value)) <;> simp_all
  simpa only [hbit,bitval,List.singleton_append] using val.2.2

end BitArithmetic
end HYM072
