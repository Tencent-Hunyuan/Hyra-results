import Formal.ThresholdEncoding
import Formal.Proof.BatchResources
import Mathlib.Tactic
namespace HYM072
open Encoding Polynomial

theorem exponent_polynomial (q : OffsetFormula) (p : Polynomial ℕ) (t : ℕ) :
    (q.exponentPoly p).eval t=q.exponent (p.eval t) := by
  induction q <;> simp_all [OffsetFormula.exponentPoly,OffsetFormula.exponent]

theorem expression_bit_bound (q : OffsetFormula) (x : Fin 8→ℚ) (b : ℕ) (h : ∀ i, ratHeight (x i)≤2^b) :
    ratHeight (q.value x)≤2^(q.exponent b) := by
  induction q with
  | input => exact h _
  | const n => simpa [OffsetFormula.value,OffsetFormula.exponent,ratHeight] using (Nat.lt_two_pow_self (n:=n+1)).le
  | neg a ha => simpa [OffsetFormula.value,OffsetFormula.exponent,ratHeight] using ha
  | inv a ha => exact (rat_height_inv _).trans ha
  | add a c ha hc => simpa only [OffsetFormula.exponent,OffsetFormula.value,pow_add] using (rat_height_add _ _).trans (Nat.mul_le_mul ha hc)
  | mul a c ha hc => simpa only [OffsetFormula.exponent,OffsetFormula.value,pow_add] using (rat_height_mul _ _).trans (Nat.mul_le_mul ha hc)

theorem binary_fraction_height (f : Fraction) : ratHeight f.value≤2^(2*f.bits.length) := by
  let N := f.bits.length
  have hp : 0<N := by simp [N,Fraction.bits]
  have hn : (payload f.numerator).length≤N := by simp [N,Fraction.bits,uint_size]; omega
  have hd : (payload f.denominator).length≤N := by simp [N,Fraction.bits,uint_size]; omega
  have n := (payload_fits hp).mp hn
  have d := (payload_fits hp).mp hd
  have nH : ratHeight (if f.negative then -(f.numerator:ℚ) else f.numerator)≤2^N := by
    split <;> simp [ratHeight] <;> omega
  have dH : ratHeight (f.denominator:ℚ)≤2^N := by simp [ratHeight]; omega
  unfold Fraction.value
  rw [div_eq_mul_inv, two_mul, pow_add]
  exact (rat_height_mul _ _).trans (Nat.mul_le_mul nH ((rat_height_inv _).trans dH))

theorem canonical_fraction_bits (q : ℚ) (b : ℕ) (h : ratHeight q≤2^b) :
    (fractionOf q).bits.length≤4*(b+1)+3 := by
  have hq := sum_fraction_encoding [q] b (by simpa using h)
  simpa using hq

theorem occurrence_threshold_size (K : ℕ) (β : ℚ) (a b : Fraction) (B : ℕ)
    (hk : K+1≤B) (hb : (fractionOf β).bits.length+1≤B) (ha : 2*a.bits.length≤B) (hd : 2*b.bits.length≤B) (upper : Bool) :
    let α := chainAlpha (chainScale K)
    let η := α*(b.value-a.value)/16
    let t := if upper then β+α*b.value-η else β+α*a.value+η
    (fractionOf t).bits.length≤4*((thresholdExpression upper).exponent B+1)+3 := by
  let x : Fin 8→ℚ := ![K,β,a.value,b.value,0,0,0,0]
  have mono {i j : ℕ} (h : i≤j) : (2:ℕ)^i≤2^j := Nat.pow_le_pow_right (by decide) h
  have hk' : ratHeight (K:ℚ)≤2^B := by simp [ratHeight]; exact hk.trans (Nat.lt_two_pow_self (n:=B)).le
  have hβ := (offset_height_from_bits β).trans (mono hb)
  have h₁ := (binary_fraction_height a).trans (mono ha)
  have h₂ := (binary_fraction_height b).trans (mono hd)
  have hh : ∀ i, ratHeight (x i)≤2^B := by
    intro i; fin_cases i <;> simp [x] <;> first | assumption | (simp [ratHeight]; exact Nat.one_le_pow _ _ (by decide))
  have val := expression_bit_bound (thresholdExpression upper) x B hh
  apply canonical_fraction_bits
  convert val using 2 <;> cases upper <;>
    simp [thresholdExpression,OffsetFormula.value,OffsetFormula.sq,OffsetFormula.sub,OffsetFormula.div,x,
      chainAlpha,chainScale,div_eq_mul_inv,sub_eq_add_neg] <;> ring
end HYM072
