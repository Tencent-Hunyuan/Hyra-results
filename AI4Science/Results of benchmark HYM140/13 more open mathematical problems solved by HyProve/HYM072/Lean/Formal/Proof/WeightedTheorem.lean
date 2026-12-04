import Formal.WeightedReduction
import Formal.Expansion
import Formal.WireLength
import Formal.Proof.WeightedReduction
import Formal.Proof.RawSize
import Mathlib.Tactic
namespace HYM072
open Encoding

/-- The corrected all-string algorithm and the quantitative promised conclusions
    of Theorem 1.2, with polynomial bit-operation running time treated separately. -/
theorem weighted_reduction_correct (pB pG : ℕ → ℝ) (rb rg : ℕ → ℚ) (B : ℕ)
    (hB : 0<B) (hp : Monotone pG) (hb : ∀ n, 0<n → pB n ≤ rb n) (hb0 : ∀ n, 0 ≤ rb n)
    (hg0 : ∀ n, 0 ≤ rg n) (hg : ∀ n, 0<n → max 1 ((4/3)*pG n) ≤ (rg n:ℝ)) :
    (∃ K : ℕ, ∀ w, ((rawExpansion rb rg B w).length : ℚ) ≤
      K*((w.length:ℚ)+1)^3*(1+rb w.length+rg w.length)^2) ∧
    (∀ w, ∃ y, occField.decode (rawExpansion rb rg B w) = some y ∧ legalOcc y) ∧
    ∀ w z, weightedField.decode w = some z → WeightedPromise pB pG w.length z →
      let m := z.2.1.length+z.2.2.1.length
      let s := occurrenceScale m (z.2.2.2.2.value-z.2.2.2.1.value)
      let out := rawExpansion rb rg B w
      let y := expandedWire z w.length
      occField.decode out = some y ∧ w.length ≤ out.length ∧
      (AffineEstimate.mk s 0 m).Fits (sourceWindow z) (resultWindow y) ∧
      (m:ℝ) ≤ s*((sourceWindow z).upper-(sourceWindow z).lower)/8 ∧
      1/(rg out.length:ℝ) ≤ (resultWindow y).upper-(resultWindow y).lower ∧
      1/((4/3)*pG out.length) ≤ (resultWindow y).upper-(resultWindow y).lower := by
  have hD (n : ℕ) (hn : 0<n) : 1 ≤ rb n + rg n := by
    have hr : (1:ℝ) ≤ (rg n : ℝ) := (le_max_left ..).trans (hg n hn)
    linarith [show (1:ℚ) ≤ rg n by exact_mod_cast hr,hb0 n]
  refine ⟨corrected_raw_expansion_length rb rg B hD hg0 (add_nonneg (hb0 _) (hg0 _)),
    raw_expansion_legal rb rg B hB,?_⟩
  intro w z read prom
  have hn : 0 < w.length := by
    cases w with
    | nil => simp [weightedField,instanceField,Field.decode,Field.pair,unaryField,readUnary] at read
    | cons => simp
  have hprom := prom
  obtain ⟨pPos,hGap,_⟩ := hprom
  have dom := (le_max_right ..).trans (hg _ hn)
  have pass := promised_expansion_branch rb rg pB pG w z read prom (hb _ hn) (by linarith) (hb0 _)
  obtain ⟨out,len⟩ := promised_raw_output rb rg B w z read pass
  have fit := expanded_affine_transfer _ _ _ _ pass
  let m := z.2.1.length+z.2.2.1.length
  let a := z.2.2.2.1.value
  let b := z.2.2.2.2.value
  let s := occurrenceScale m (b-a)
  let y := expandedWire z w.length
  let L := (rawExpansion rb rg B w).length
  have pos : a<b := sub_pos.mp (by exact_mod_cast (lt_of_lt_of_le (one_div_pos.mpr pPos) hGap))
  have budget := (scale_error_budget m (b-a) (sub_pos.mpr pos)).2
  have bg := both_gap_promises pG rg m w.length L a b pPos hGap (hp len)
    ((le_max_right ..).trans (hg _ (hn.trans_le len)))
  dsimp only
  refine ⟨out,len,fit,?_,?_⟩
  · change (m:ℝ) ≤ (s:ℝ)*((b:ℝ)-(a:ℝ))/8
    have h' : (8:ℝ)*m ≤ s*((b:ℝ)-(a:ℝ)) := by exact_mod_cast budget
    linarith
  · have yl : y.2.2.2.1.value = s*a+m := affine_threshold_value _ _ _
    have yu : y.2.2.2.2.value = s*b-m := by
      change (affineThreshold s z.2.2.2.2 (-(m:ℤ))).value = _
      rw [affine_threshold_value,Int.cast_neg,Int.cast_natCast,sub_eq_add_neg]
    change 1/(rg L:ℝ) ≤ (y.2.2.2.2.value:ℝ)-(y.2.2.2.1.value:ℝ) ∧
      1/((4/3)*pG L) ≤ (y.2.2.2.2.value:ℝ)-(y.2.2.2.1.value:ℝ)
    rw [yu,yl,← Rat.cast_sub]; exact bg
end HYM072
