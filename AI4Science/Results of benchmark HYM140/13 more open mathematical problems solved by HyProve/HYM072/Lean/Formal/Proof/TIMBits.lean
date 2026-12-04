import Formal.TIMBits
import Formal.Proof.TIMResources
import Formal.Proof.ThresholdEncoding
import Mathlib.Tactic
namespace HYM072
open Encoding
private theorem bit_le {q : ℚ} {a b : ℕ} (h : FitsRat q a) (s : a≤b) : FitsRat q b :=
  h.trans (Nat.pow_le_pow_right (by decide) s)
private theorem bit_mul {p q : ℚ} {a b : ℕ} (h : FitsRat p a) (k : FitsRat q b) : FitsRat (p*q) (a+b) := by
  unfold FitsRat; rw [pow_add]; exact (rat_height_mul _ _).trans (Nat.mul_le_mul h k)
private theorem bit_add {p q : ℚ} {a b : ℕ} (h : FitsRat p a) (k : FitsRat q b) : FitsRat (p+q) (a+b) := by
  unfold FitsRat; rw [pow_add]; exact (rat_height_add _ _).trans (Nat.mul_le_mul h k)
private theorem bit_neg {q : ℚ} {a : ℕ} (h : FitsRat q a) : FitsRat (-q) a := by simpa [FitsRat,ratHeight] using h
private theorem bit_sub {p q : ℚ} {a b : ℕ} (h : FitsRat p a) (k : FitsRat q b) : FitsRat (p-q) (a+b) := by
  simpa [sub_eq_add_neg] using bit_add h (bit_neg k)
private theorem bit_div {p q : ℚ} {a b : ℕ} (h : FitsRat p a) (k : FitsRat q b) : FitsRat (p/q) (a+b) := by
  rw [div_eq_mul_inv]; exact bit_mul h ((rat_height_inv q).trans k : FitsRat q⁻¹ b)
private theorem bit_nat {m e : ℕ} (h : m≤e) : FitsRat (m:ℚ) e := by
  simp only [FitsRat,ratHeight,Rat.num_natCast,Int.natAbs_natCast,Rat.den_natCast]
  exact (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=m))).trans (Nat.pow_le_pow_right (by decide) h)
private theorem bit_abs {q : ℚ} {a : ℕ} (h : FitsRat q a) : FitsRat |q| a := by
  rcases le_total 0 q with p|p
  · simpa [abs_of_nonneg p] using h
  · rw [abs_of_nonpos p]; exact bit_neg h
private theorem bit_maxZero {q : ℚ} {e : ℕ} (h : FitsRat q e) : FitsRat (max q 0) e := by
  rcases le_total q 0 with l|r
  · rw [max_eq_right l]; exact bit_nat (m:=0) (Nat.zero_le _)
  · simpa [max_eq_left r] using h
private theorem bit_sum {m : ℕ} {t : Fin m→ℚ} {B : ℕ} (h : ∀ i,FitsRat (t i) B) : FitsRat (∑ i,t i) (m*B) := by
  induction m with
  | zero => simp [FitsRat,ratHeight]
  | succ m ih =>
    rw [Fin.sum_univ_succ,Nat.succ_mul,add_comm (m*B)]
    exact bit_add (h 0) (ih (fun i => h i.succ))

private theorem signed_bit_calculation {n : ℕ} (p : PauliListing n) (a b : ℚ) (A F : ℕ)
    (m : p.bonds.length≤A) (small : 16≤F) (ha : FitsRat a F) (hb : FitsRat b F)
    (hf : ∀ z∈p.fields,FitsRat z.1 F) (hz : ∀ z∈p.bonds,FitsRat z.1 F)
    (ds : signedScale p.bonds.length (isingBudget p) (b-a)≤F)
    (g : let d := signedScale p.bonds.length (isingBudget p) (b-a)
         let y := antiferroListing p d
         let v := antiferroThresholds p a b d
         y.fields.length≤F ∧ commonPinWeight y.fields.length (5/4*isingBudget y) ((v.2-v.1)/8)≤F) :
    let z := signedDescription p a b
    let e := (32+16*A)*F
    (∀ u∈z.listing.fields,FitsRat u.1 e) ∧ (∀ u∈z.listing.bonds,FitsRat u.1 e) ∧
      FitsRat z.lower e ∧ FitsRat z.upper e := by
  let d := signedScale p.bonds.length (isingBudget p) (b-a)
  let y := antiferroListing p d
  let v := antiferroThresholds p a b d
  let W := commonPinWeight y.fields.length (5/4*isingBudget y) ((v.2-v.1)/8)
  let e := (32+16*A)*F
  have nat (j : ℕ) (l : j≤F) := bit_nat l
  have one : FitsRat 1 F := nat 1 (by omega)
  have four : FitsRat 4 F := nat 4 (by omega)
  have rho : FitsRat (5/4) F := bit_le (bit_div (bit_nat (m:=5) le_rfl) (bit_nat (m:=4) le_rfl)) (by omega)
  have scale := nat d ds
  have square : FitsRat ((d:ℚ)^2) (2*F) := by simpa [pow_two,two_mul] using bit_mul scale scale
  have neg (i) : FitsRat (negativeWeight p i) F := bit_maxZero (bit_neg (hz _ (p.bonds.get_mem i)))
  have yfield (z) (mem : z∈y.fields) : FitsRat z.1 (4*F) := by
    rcases List.mem_append.mp mem with src|new
    · obtain ⟨u,h,rfl⟩ := List.mem_map.mp src; exact bit_le (bit_abs (hf u h)) (by omega)
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp new
      exact bit_le (bit_mul (neg i) (bit_sub square one)) (by omega)
  have ybond (z) (mem : z∈y.bonds) : FitsRat z.1 (2*F) := by
    rcases List.mem_append.mp mem with src|new
    · rcases List.mem_append.mp src with src|new
      · obtain ⟨u,h,rfl⟩ := List.mem_map.mp src; exact bit_le (bit_maxZero (hz u h)) (by omega)
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp new; exact bit_le (bit_mul (neg i) scale) (by omega)
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp new; exact bit_le (bit_mul (neg i) scale) (by omega)
  have wbit : FitsRat (W:ℚ) F := nat W g.2
  have mf : FitsRat (y.fields.length:ℚ) F := nat _ g.1
  have slack : 5*F≤e := by dsimp [e]; nlinarith only [Nat.zero_le (A*F)]
  have shifted : FitsRat (antiferroShift p d) (A*(3*F)) := by
    apply bit_le (bit_sum (fun i => bit_le (bit_mul (neg i) square) (show F+2*F≤3*F by omega)))
    exact Nat.mul_le_mul_right _ m
  have quarter := bit_div (bit_sub hb ha) four
  have vl := bit_add (bit_sub ha shifted) quarter
  have vu := bit_sub (bit_sub hb shifted) quarter
  have eighth := bit_div (bit_sub vu vl) (show FitsRat 8 F from nat 8 (by omega))
  have pin := bit_mul (bit_mul rho wbit) mf
  refine ⟨?_,?_,?_⟩
  · intro z hm
    rcases List.mem_append.mp hm with orig|new
    · obtain ⟨u,h,rfl⟩ := List.mem_map.mp orig; exact bit_le (yfield u h) (by omega)
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp new; exact bit_le wbit (by omega)
  · intro z hm
    rcases List.mem_append.mp hm with orig|new
    · obtain ⟨u,h,rfl⟩ := List.mem_map.mp orig; exact bit_le (ybond u h) (by omega)
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp new; exact bit_le (bit_mul rho (yfield _ (y.fields.get_mem i))) (by omega)
  · change FitsRat (transverseThresholds y.fields.length v.1 v.2 W).1 e ∧ FitsRat (transverseThresholds y.fields.length v.1 v.2 W).2 e
    unfold transverseThresholds; split_ifs
    · exact ⟨bit_le vl (by dsimp [e]; nlinarith only [Nat.zero_le (A*F)]),bit_le vu (by dsimp [e]; nlinarith only [Nat.zero_le (A*F)])⟩
    · exact ⟨bit_le (bit_sub (bit_add vl eighth) pin) (by dsimp [e]; nlinarith only [Nat.zero_le (A*F)]),
        bit_le (bit_sub (bit_sub vu eighth) pin) (by dsimp [e]; nlinarith only [Nat.zero_le (A*F)])⟩
private theorem listing_length_bound {n : ℕ} (p : PauliListing n) (a b : ℚ) (E : ℕ)
    (hf : ∀ z∈p.fields,FitsRat z.1 E) (hz : ∀ z∈p.bonds,FitsRat z.1 E)
    (ha : FitsRat a E) (hb : FitsRat b E) :
    let B := 4*(E+1)+3
    (weightedField.write (p.wire a b)).length≤n+7+(B+4*n+8)*(p.fields.length+p.bonds.length)+2*B := by
  let B := 4*(E+1)+3
  have concat {α : Type} (xs : List α) (f : α→Bits) (K : ℕ) (h : ∀ z∈xs,(f z).length≤K) :
      (xs.flatMap f).length≤xs.length*K := by
    induction xs with
    | nil => simp
    | cons z xs ih =>
      have tail := ih (fun u hu => h u (by simp [hu])); have head := h z (by simp)
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega
  let as := (p.wire a b).2.1
  let zs := (p.wire a b).2.2.1
  have fcnt : as.length=p.fields.length := List.length_map ..
  have zcnt : zs.length=p.bonds.length := List.length_map ..
  have f := concat as (fracField.pair intField).write (B+4*n+6) (by
    intro z h; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have num := canonical_fraction_bits v.1 E (hf v hv)
    have index := crude_uint_size v.2.val; have max := v.2.isLt
    change ((fractionOf v.1).bits++uint v.2.val).length≤_; rw [List.length_append]; dsimp [B]; omega)
  have z := concat zs (fracField.pair edgeField).write (B+4*n+6) (by
    intro z h; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    have num := canonical_fraction_bits v.1 E (hz v hv)
    have i := crude_uint_size v.2.first.val; have j := crude_uint_size v.2.second.val
    have u := v.2.first.isLt; have x := v.2.second.isLt
    change ((fractionOf v.1).bits++(uint v.2.first.val++uint v.2.second.val)).length≤_
    simp only [List.length_append]; dsimp [B]; omega)
  have ca := crude_uint_size as.length; have cz := crude_uint_size zs.length
  have aB := canonical_fraction_bits a E ha; have bB := canonical_fraction_bits b E hb
  change (unarySize n ++ ((uint as.length++as.flatMap (fracField.pair intField).write) ++
    ((uint zs.length++zs.flatMap (fracField.pair edgeField).write) ++ ((fractionOf a).bits++(fractionOf b).bits)))).length≤_
  simp only [unarySize,List.length_append,List.length_replicate,List.length_singleton]
  dsimp only [B] at f z; rw [fcnt] at ca f; rw [zcnt] at cz z
  rw [fcnt,zcnt]
  nlinarith only [aB,bB,ca,cz,f,z]

theorem signed_description_encoding {n : ℕ} (p : PauliListing n) (a b : ℚ) (A H : ℕ) (size : n≤A) (ab : a<b)
    (f : p.fields.length≤A) (m : p.bonds.length≤A) (ginv : 1/(b-a)≤A)
    (hf : ∀ z∈p.fields,|z.1|≤A) (hz : ∀ z∈p.bonds,|z.1|≤A)
    (af : ∀ z∈p.fields,FitsRat z.1 H) (az : ∀ z∈p.bonds,FitsRat z.1 H) (aa : FitsRat a H) (bb : FitsRat b H) :
    let z := signedDescription p a b
    (weightedField.write (boundedWeightWire z.listing z.lower z.upper)).length≤timEncodingBound A H := by
  let d := signedScale p.bonds.length (isingBudget p) (b-a)
  let y := antiferroListing p d
  let v := antiferroThresholds p a b d
  let W := commonPinWeight y.fields.length (5/4*isingBudget y) ((v.2-v.1)/8)
  let F := timBitBudget A H
  let z := signedDescription p a b
  let k := weightPadding z.listing z.lower z.upper
  have ds := mediator_scale_resource p (b-a) A (sub_pos.mpr ab) f m ginv hf hz
  obtain ⟨yf,_,yy⟩ := mediator_listing_resources p d A (Nat.le_max_left ..) ds f m hf hz
  change y.fields.length≤2*A at yf
  change isingBudget y≤mediatorMassBound A at yy
  have eps : (v.2-v.1)/8=(b-a)/16 := by simp [v,antiferroThresholds]; ring
  have ww : W≤transverseWeightBound A := by
    unfold W; rw [eps]; apply pin_weight_resource _ _ _ _ _ yf _ _ (sub_pos.mpr ab) ginv
    · have := (pauli_coefficient_bound y).1; positivity
    · linarith [(pauli_coefficient_bound y).1]
  have enough : H≤F := by unfold F timBitBudget; omega
  obtain ⟨af',az',lo,hi⟩ := signed_bit_calculation p a b A F m (by unfold F timBitBudget; omega)
    (bit_le aa enough) (bit_le bb enough) (fun u hu => bit_le (af u hu) enough) (fun u hu => bit_le (az u hu) enough)
    (by unfold F timBitBudget; omega) (show y.fields.length≤F ∧ W≤F by unfold F timBitBudget; omega)
  let E := timComponentExponent A H
  change ∀ u∈z.listing.fields,FitsRat u.1 E at af'
  change ∀ u∈z.listing.bonds,FitsRat u.1 E at az'
  have padF (u) (hm : u∈(z.listing.pad k).fields) : FitsRat u.1 E := by
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hm; exact af' x h
  have padZ (u) (hm : u∈(z.listing.pad k).bonds) : FitsRat u.1 E := by
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hm; exact az' x h
  have bits := listing_length_bound (z.listing.pad k) z.lower z.upper E padF padZ lo hi
  obtain ⟨size',cnt,_⟩ := signed_description_resources p a b A size ab f m ginv hf hz
  change z.size+k≤finalTIMQubitBound A at size'
  simp only [boundedWeightWire,PauliListing.wire,List.length_map] at cnt
  change (z.listing.pad k).fields.length+(z.listing.pad k).bonds.length≤9*A at cnt
  apply bits.trans; dsimp only [timEncodingBound,E]; gcongr

end HYM072
