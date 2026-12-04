import Formal.RatioExpressions
import Formal.Proof.SourceGap
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

namespace HYM072
namespace BitArithmetic
open Encoding StackProgram

private theorem numeral (k : ℕ) (x : I → ℕ) : (WordExpr.numeral k).eval x=k := by
  simp [WordExpr.numeral,WordExpr.eval,word_value_unpack,unpack_payload]

theorem ratio_expression_natural (n : WordExpr I) (x : I → ℕ) :
    (RatioExpr.ofWord n).eval x=n.eval x := by simp [RatioExpr.ofWord,RatioExpr.eval,numeral]

theorem ratio_expression_fraction (s n d : WordExpr I) (x : I → ℕ) (f : Fraction)
    (hs : s.eval x=f.negative.toNat) (hn : n.eval x=f.numerator) (hd : d.eval x=f.denominator) :
    (RatioExpr.fraction s n d).eval x=f.value := by
  cases f with | mk sign num den pos =>
    cases sign <;> simp_all [RatioExpr.eval,RatioExpr.fraction,WordExpr.eval,Operation.apply,numeral,Fraction.value]

theorem ratio_expression_negation (a : RatioExpr I) (x : I → ℕ) :
    a.swap.eval x= -a.eval x := by simp [RatioExpr.swap,RatioExpr.eval,← neg_div]

theorem ratio_expression_addition (a b : RatioExpr I) (x : I → ℕ) (ha : 0<a.den.eval x) (hb : 0<b.den.eval x) :
    (a.add b).eval x=a.eval x+b.eval x := by
  simp only [RatioExpr.add,RatioExpr.eval,WordExpr.eval,Operation.apply,Nat.cast_add,Nat.cast_mul]
  change ((↑(a.pos.eval x*b.den.eval x+b.pos.eval x*a.den.eval x):ℚ)-↑(a.neg.eval x*b.den.eval x+b.neg.eval x*a.den.eval x))/↑(a.den.eval x*b.den.eval x)=_
  push_cast
  have ha' : (a.den.eval x : ℚ)≠0 := by exact_mod_cast ha.ne'
  have hb' : (b.den.eval x : ℚ)≠0 := by exact_mod_cast hb.ne'
  field_simp; ring

theorem ratio_expression_product (a b : RatioExpr I) (x : I → ℕ) :
    (a.mul b).eval x=a.eval x*b.eval x := by
  simp [RatioExpr.mul,RatioExpr.eval,WordExpr.eval,Operation.apply,div_mul_div_comm]; ring

private theorem signed_parts (p m : ℕ) :
    (if p<m then -(((p-m)+(m-p):ℕ):ℚ) else (((p-m)+(m-p):ℕ):ℚ))=(p:ℚ)-m := by
  by_cases h : p<m
  · simp [h,Nat.sub_eq_zero_of_le h.le,Nat.cast_sub h.le]
  · simp [h,Nat.sub_eq_zero_of_le (not_lt.mp h),Nat.cast_sub (not_lt.mp h)]

theorem ratio_expression_fields (a : RatioExpr I) (x : I → ℕ) :
    (if a.signBit.eval x=1 then -(a.magnitude.eval x:ℚ) else (a.magnitude.eval x:ℚ))/a.den.eval x=a.eval x := by
  simp only [RatioExpr.signBit,RatioExpr.magnitude,RatioExpr.eval,WordExpr.eval,Operation.apply]
  congr 1
  simpa using signed_parts (a.pos.eval x) (a.neg.eval x)

private theorem ceil_ratio (n d : ℕ) (hd : 0<d) : ⌈(n:ℚ)/d⌉₊=(n+d-1)/d := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.ceil_le,div_le_iff₀ (by exact_mod_cast hd),Nat.div_le_iff_le_mul_add_pred hd]
  norm_cast
  rw [Nat.mul_comm k d]
  omega

private theorem positive_difference (a : RatioExpr I) (x : I → ℕ) (h : 0≤a.eval x) (hd : 0<a.den.eval x) :
    a.eval x=((a.pos.eval x-a.neg.eval x:ℕ):ℚ)/a.den.eval x := by
  have hden : (0:ℚ)<a.den.eval x := by exact_mod_cast hd
  have hh := (le_div_iff₀ hden).mp h
  have diff : (a.neg.eval x:ℚ)≤a.pos.eval x := by simpa using hh
  simp [RatioExpr.eval,Nat.cast_sub (show a.neg.eval x≤a.pos.eval x by exact_mod_cast diff)]

theorem rounding_scale_expression (m : WordExpr I) (g : RatioExpr I) (x : I → ℕ)
    (hd : 0<g.den.eval x) (hg : 0<g.eval x) :
    (scaleExpression m g).eval x=occurrenceScale (m.eval x) (g.eval x) := by
  let d := g.pos.eval x-g.neg.eval x
  let n := 8*m.eval x*g.den.eval x
  have eg : g.eval x=(d:ℚ)/g.den.eval x := positive_difference g x hg.le hd
  have dp : 0<d := by
    by_contra! h
    have dz : d=0 := by omega
    rw [eg,dz] at hg; norm_num at hg
  have frac : (8*m.eval x:ℚ)/g.eval x=(n:ℚ)/d := by
    rw [eg]; simp [n,div_div_eq_mul_div]
  simp only [scaleExpression,WordExpr.eval,Operation.apply,numeral,occurrenceScale,frac,ceil_ratio n d dp]
  change (n+d-1)/d+(decide ((n+d-1)/d<1)).toNat=max 1 ((n+d-1)/d)
  generalize (n+d-1)/d=k
  cases k <;> simp

theorem rounding_repeat_expression (s : WordExpr I) (w : RatioExpr I) (x : I → ℕ)
    (hd : 0<w.den.eval x) (hw : 0≤w.eval x) :
    (repeatExpression s w).eval x=repeats (s.eval x) (w.eval x) := by
  let p := w.pos.eval x-w.neg.eval x
  let d := w.den.eval x
  let n := 2*s.eval x*p+d
  have dp : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  have eq : (s.eval x:ℚ)*w.eval x+1/2=(n:ℚ)/(2*d:ℕ) := by
    rw [positive_difference w x hw hd]
    simp only [n,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    change (s.eval x:ℚ)*(p/d)+1/2=(2*s.eval x*p+d)/(2*d)
    field_simp <;> ring
  simp only [repeatExpression,WordExpr.eval,Operation.apply,numeral,repeats,eq,Nat.floor_div_eq_div]
  rfl

end BitArithmetic
end HYM072
