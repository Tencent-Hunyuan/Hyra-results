import Formal.Expansion
import Formal.WireLength
import Formal.Proof.ExpansionSize
import Mathlib.Tactic
namespace HYM072
open Encoding

private theorem concatenated_length {α : Type} (f : α → Bits) (xs : List α) (k : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

private theorem occurrence_length_bound (z : OccWire) (h : legalOcc z) :
    (occField.write z).length ≤
    z.1+7+(4*z.1+8)*(z.2.1.length+z.2.2.1.length)+z.2.2.2.1.bits.length+z.2.2.2.2.bits.length := by
  obtain ⟨n,as,zs,a,b⟩ := z
  obtain ⟨ha,hz,_⟩ := h
  have h₁ := concatenated_length uint as (2*n+3) (fun u h => by
    have : u < n := ha u h
    have := crude_uint_size u; omega)
  have h₂ := concatenated_length edgeField.write zs (4*n+6) (fun ⟨u,v⟩ h => by
    obtain ⟨hu,hv,_⟩ := hz _ h
    have h₁ := crude_uint_size u; have h₂ := crude_uint_size v
    change (uint u ++ uint v).length ≤ _
    rw [List.length_append]; omega)
  have hs := crude_uint_size as.length
  have ht := crude_uint_size zs.length
  change ((unarySize n) ++ ((uint as.length ++ as.flatMap uint) ++
    ((uint zs.length ++ zs.flatMap edgeField.write) ++ (a.bits ++ b.bits)))).length ≤ _
  simp only [unarySize,List.length_append,List.length_replicate,List.length_singleton]
  nlinarith

private theorem source_threshold_lengths (w : Bits) (z : WeightedWire)
    (h : weightedField.decode w = some z) :
    z.2.2.2.1.bits.length ≤ w.length ∧ z.2.2.2.2.bits.length ≤ w.length := by
  rw [decode_exact weighted_exact _ _ h]
  rcases z with ⟨n,as,zs,a,b⟩
  simp only [weightedField,instanceField,Field.pair,fracField,List.length_append]
  omega

set_option maxHeartbeats 800000 in
private theorem expanded_length (w : Bits) (z : WeightedWire) (rb rg : ℚ)
    (read : weightedField.decode w = some z) (pass : admissibleWeights z w.length rb rg = true)
    (hD : 1 ≤ rb+rg) (hrg : 0 ≤ rg) :
    ((occField.write (expandedWire z w.length)).length : ℚ) ≤
      500*((w.length : ℚ)+1)^3*(rb+rg)^2 := by
  obtain ⟨hn,hm⟩ := weighted_raw_counts _ _ read
  obtain ⟨hab,hbb⟩ := source_threshold_lengths _ _ read
  have hv := expanded_legal _ _ _ _ pass
  have hout := occurrence_length_bound _ hv
  rcases z with ⟨n,as,zs,a,b⟩
  let N := w.length
  let m := as.length+zs.length
  let g := b.value-a.value
  let s := occurrenceScale m g
  let D := rb+rg
  have hN : 1 ≤ N := by
    have := hab
    change a.bits.length ≤ N at this
    have pos : 0 < a.bits.length := by simp [Fraction.bits]
    omega
  simp [admissibleWeights,List.all_eq_true] at pass
  obtain ⟨⟨⟨hg,hcap⟩,ha⟩,hz⟩ := pass
  have hs : (s:ℚ) ≤ 10*N*D := validated_scale_cap _ _ _ _ hN hD (sub_pos.mpr hg) (by exact_mod_cast hcap)
  let X := (repeatedLabels s as).length
  let Z := (repeatedLabels s zs).length
  have ax : (X:ℚ) ≤ as.length*(11*N*D^2) := repeated_labels_cap _ _ _ (by
    rintro ⟨q,u⟩ hp
    obtain ⟨_,h0,hb⟩ := ha _ _ hp
    exact validated_repeat_cap N s D q.value hN hD h0 (hb.trans (by dsimp [D]; linarith)) hs)
  have zz : (Z:ℚ) ≤ zs.length*(11*N*D^2) := repeated_labels_cap _ _ _ (by
    rintro ⟨q,u,v⟩ hp
    obtain ⟨_,_,_,h0,hb⟩ := hz _ _ _ hp
    exact validated_repeat_cap N s D q.value hN hD h0 (hb.trans (by dsimp [D]; linarith)) hs)
  have hm' : (m : ℚ) ≤ N := by exact_mod_cast hm
  have count : (X:ℚ)+Z ≤ 11*N^2*D^2 := by
    have hcc := add_le_add ax zz
    have hm'' : (as.length:ℚ)+zs.length ≤ N := by exact_mod_cast hm
    nlinarith [mul_le_mul_of_nonneg_right hm'' (show (0:ℚ) ≤ 11*N*D^2 by positivity)]
  have hnum : max (max n N) 2 ≤ N+2 := by change n ≤ N at hn; omega
  have th₁ := affine_threshold_bits s a m
  have th₂ := affine_threshold_bits s b (-(m:ℤ))
  simp only [Int.natAbs_neg,Int.natAbs_natCast] at th₁ th₂
  change a.bits.length ≤ N at hab
  change b.bits.length ≤ N at hbb
  have ht : (affineThreshold s a m).bits.length + (affineThreshold s b (-(m:ℤ))).bits.length ≤
      8*N+4*(s+m)+10 := by omega
  let v := max (max n N) 2
  change (occField.write (expandedWire (n,as,zs,a,b) N)).length ≤ v+7+(4*v+8)*(X+Z)+(affineThreshold s a m).bits.length+
    (affineThreshold s b (-(m:ℤ))).bits.length at hout
  have hnout : (occField.write (expandedWire (n,as,zs,a,b) N)).length ≤
      (N+2)+7+(4*(N+2)+8)*(X+Z)+(8*N+4*(s+m)+10) := by
    apply hout.trans
    change v ≤ N+2 at hnum
    have hscale : (4*v+8)*(X+Z) ≤ (4*(N+2)+8)*(X+Z) := by gcongr
    omega
  have hu : (((occField.write (expandedWire (n,as,zs,a,b) N)).length : ℕ):ℚ) ≤
      (N+2)+7+(4*(N+2)+8)*((X:ℚ)+Z)+(8*N+4*((s:ℚ)+m)+10) := by exact_mod_cast hnout
  apply hu.trans
  change _ ≤ 500*((N:ℚ)+1)^3*D^2
  have hN' : (1:ℚ) ≤ N := by exact_mod_cast hN
  have hd : D ≤ D^2 := by nlinarith [mul_nonneg (show 0 ≤ D-1 by linarith) (show 0 ≤ D by linarith)]
  have hd' : 1 ≤ D^2 := hD.trans hd
  have cc := mul_le_mul_of_nonneg_left count (show (0:ℚ) ≤ 4*(N+2)+8 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hd (show (0:ℚ) ≤ N by positivity),
    mul_le_mul_of_nonneg_left hd' (show (0:ℚ) ≤ N by positivity),sq_nonneg (N:ℚ),
    show (0:ℚ) ≤ (N:ℚ)^3*D^2 by positivity,show (0:ℚ) ≤ (N:ℚ)^2*D^2 by positivity]

theorem corrected_raw_expansion_length (rb rg : ℕ → ℚ) (B : ℕ)
    (dom : ∀ n, 0 < n → 1 ≤ rb n+rg n) (hr : ∀ n, 0 ≤ rg n) (hd0 : 0 ≤ rb 0+rg 0) :
    ∃ K : ℕ, ∀ w, ((rawExpansion rb rg B w).length : ℚ) ≤
      K*((w.length:ℚ)+1)^3*(1+rb w.length+rg w.length)^2 := by
  let f : OccWire := (2,[],[],fractionOf 0,fractionOf B)
  let K := max 500 (occField.write f).length
  use K
  intro w
  let N := w.length
  have hd : 0 ≤ rb N+rg N := by by_cases h : N=0; simpa [h] using hd0; linarith [dom N (by omega)]
  have hs : 1 ≤ (1+rb N+rg N)^2 := by nlinarith [sq_nonneg (rb N+rg N)]
  have hc : (1:ℚ) ≤ ((N:ℚ)+1)^3 := one_le_pow₀ (by linarith [show (0:ℚ) ≤ N by positivity])
  have hf : ((occField.write f).length : ℚ) ≤ K*((N:ℚ)+1)^3*(1+rb N+rg N)^2 := by
    have hk : ((occField.write f).length : ℚ) ≤ K := by exact_mod_cast (Nat.le_max_right 500 _)
    calc _ ≤ (K:ℚ)*1*1 := by simpa using hk
         _ ≤ _ := by gcongr
  cases read : weightedField.decode w with
  | none => simpa [rawExpansion,read,N,f] using hf
  | some z =>
    by_cases hp : admissibleWeights z N (rb N) (rg N) = true
    · have hn : 0 < N := by
        have hh := (source_threshold_lengths w z read).1
        have : 0 < z.2.2.2.1.bits.length := by simp [Fraction.bits]
        exact lt_of_lt_of_le this hh
      have he := expanded_length _ _ _ _ read hp (dom N hn) (hr N)
      simp only [rawExpansion,read,show admissibleWeights z w.length (rb w.length) (rg w.length) = true from hp,ite_true]
      apply he.trans
      have hsq : (rb N+rg N)^2 ≤ (1+rb N+rg N)^2 := by nlinarith
      have hK : (500:ℚ) ≤ K := by exact_mod_cast (Nat.le_max_left 500 (occField.write f).length)
      change 500*((N:ℚ)+1)^3*(rb N+rg N)^2 ≤ K*((N:ℚ)+1)^3*(1+rb N+rg N)^2
      gcongr
    · simpa [rawExpansion,read,show ¬admissibleWeights z w.length (rb w.length) (rg w.length) = true from hp,N,f] using hf
end HYM072
