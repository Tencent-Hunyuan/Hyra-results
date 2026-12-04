import Formal.WeightedReduction
import Formal.Proof.WireEnergy
import Formal.Proof.WireLength
import Formal.Proof.Affine
import Mathlib.Tactic
namespace HYM072
open Encoding

theorem promised_expansion_branch (rb rg : ℕ → ℚ) (pB pG : ℕ → ℝ) (w : Bits) (z : WeightedWire)
    (read : weightedField.decode w = some z) (prom : WeightedPromise pB pG w.length z)
    (hb : pB w.length ≤ rb w.length) (hr : pG w.length ≤ rg w.length)
    (rb0 : 0 ≤ rb w.length) : admissibleWeights z w.length (rb w.length) (rg w.length) = true := by
  obtain ⟨_,hc⟩ := weighted_raw_counts _ _ read
  obtain ⟨n,as,zs,a,b⟩ := z
  obtain ⟨hpos,hgap,ha,hz⟩ := prom
  let N := w.length
  let g := b.value-a.value
  have greal : 0 < (g:ℝ) := lt_of_lt_of_le (one_div_pos.mpr hpos) hgap
  have gpos : 0 < g := by exact_mod_cast greal
  have gd : 1 ≤ ((rb N + rg N)*g : ℚ) := by
    have h₁ : 1 ≤ pG N * (g:ℝ) := by linarith [(div_le_iff₀ hpos).mp hgap]
    have h₂ := mul_le_mul_of_nonneg_right (show pG N ≤ ((rb N+rg N : ℚ):ℝ) by
      push_cast; linarith [show (0:ℝ) ≤ rb N by exact_mod_cast rb0]) greal.le
    exact_mod_cast h₁.trans h₂
  have cap : 8*(as.length+zs.length : ℚ) ≤ 9*N*(rb N+rg N)*g := by
    have hlen : (as.length+zs.length : ℚ) ≤ N := by exact_mod_cast hc
    have hh := mul_le_mul_of_nonneg_left gd (show (0:ℚ) ≤ N by positivity)
    nlinarith
  simp only [admissibleWeights,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Prod.forall]
  refine ⟨⟨⟨gpos,cap⟩,?_⟩,?_⟩
  · intro q u h
    obtain ⟨hv,hq,hg⟩ := ha q u h
    exact ⟨hv,hq,by exact_mod_cast hg.trans hb⟩
  · intro q u v h
    obtain ⟨hu,hv,hne,hq,hg⟩ := hz q u v h
    exact ⟨hu,hv,hne,hq,by exact_mod_cast hg.trans hb⟩

theorem promised_raw_output (rb rg : ℕ → ℚ) (B : ℕ) (w : Bits) (z : WeightedWire)
    (h : weightedField.decode w = some z)
    (branch : admissibleWeights z w.length (rb w.length) (rg w.length) = true) :
    occField.decode (rawExpansion rb rg B w) = some (expandedWire z w.length) ∧
      w.length ≤ (rawExpansion rb rg B w).length := by
  simp only [rawExpansion,h,branch,ite_true]
  refine ⟨decode_written occurrence_codec _,?_⟩
  obtain ⟨n,as,zs,a,b⟩ := z
  have hh : w.length ≤ max (max n w.length) 2 := (Nat.le_max_right ..).trans (Nat.le_max_left ..)
  simp only [expandedWire,occField,instanceField,Field.pair,unaryField,unarySize,List.length_append,
    List.length_replicate,List.length_singleton]
  omega

theorem expanded_affine_transfer (z : WeightedWire) (N : ℕ) (rb rg : ℚ)
    (h : admissibleWeights z N rb rg = true) :
    let m := z.2.1.length+z.2.2.1.length
    let s := occurrenceScale m (z.2.2.2.2.value-z.2.2.2.1.value)
    (AffineEstimate.mk s 0 m).Fits (sourceWindow z) (resultWindow (expandedWire z N)) := by
  have he := expanded_wire_energy _ _ _ _ h
  obtain ⟨n,as,zs,a,b⟩ := z
  let m := as.length+zs.length
  let s := occurrenceScale m (b.value-a.value)
  have hs : 0<s := lt_of_lt_of_le (by decide : 0<1) (Nat.le_max_left ..)
  refine ⟨show (0:ℝ) < s from by exact_mod_cast hs,show (0:ℝ) ≤ m from by positivity,?_,?_,?_⟩
  · simp only [zero_add]
    apply he.trans
    nlinarith [show (0:ℝ) ≤ m by positivity]
  · change ((affineThreshold s a m).value : ℝ) = 0+(s:ℝ)*(a.value:ℝ)+(m:ℝ)
    rw [affine_threshold_value]
    push_cast
    ring
  · change ((affineThreshold s b (-(m:ℤ))).value : ℝ) = 0+(s:ℝ)*(b.value:ℝ)-(m:ℝ)
    rw [affine_threshold_value]
    push_cast
    ring

theorem both_gap_promises (pG : ℕ → ℝ) (rg : ℕ → ℚ) (m N L : ℕ) (a b : ℚ)
    (hp : 0 < pG N) (hin : 1/pG N ≤ (b-a : ℚ)) (mono : pG N ≤ pG L)
    (hdom : (4/3)*pG L ≤ (rg L : ℝ)) :
    let s := occurrenceScale m (b-a)
    let out := (((s*b-m)-(s*a+m) : ℚ):ℝ)
    1/(rg L:ℝ) ≤ out ∧ 1/((4/3)*pG L) ≤ out := by
  have hg : 0 < (↑(b-a) : ℝ) := lt_of_lt_of_le (one_div_pos.mpr hp) hin
  have hb : a<b := sub_pos.mp (by exact_mod_cast hg)
  have h := output_thresholds m a b hb
  let s := occurrenceScale m (b-a)
  have h' : (3/4)*((b-a:ℚ):ℝ) ≤ (((s*b-m)-(s*a+m):ℚ):ℝ) := by
    change ((3:ℚ)/4)*(b-a) ≤ ((s*b-m)-(s*a+m)) at h
    have hc := (Rat.cast_le (K := ℝ)).mpr h
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using hc
  have hp' : 0 < pG L := hp.trans_le mono
  have hbudget : 1/((4/3)*pG L) ≤ (3/4)*((b-a:ℚ):ℝ) := by
    calc
      _ = (3/4)*(1/pG L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le hp mono).trans hin) (by norm_num)
  exact ⟨(one_div_le_one_div_of_le (by positivity) hdom).trans (hbudget.trans h'), hbudget.trans h'⟩
end HYM072
