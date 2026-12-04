import Formal.TIMInputSize
import Formal.Proof.TIMInput
import Mathlib.Tactic
namespace HYM072
open Polynomial Encoding
private theorem fraction_in_length (xs : List Fraction) (q : Fraction) (hq : q∈xs) :
    q.bits.length≤(xs.flatMap Fraction.bits).length := by
  induction xs with
  | nil => simp at hq
  | cons z xs ih =>
    simp only [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp hq with rfl|mem; omega; have := ih mem; omega

theorem tim_input_size_fields (w : Bits) (z : TIMWire) (rd : timField.decode w=some z) :
    z.1≤w.length ∧ FitsRat z.lower (2*w.length) ∧ FitsRat z.upper (2*w.length) ∧
      ∀ q∈(z.2.1++z.2.2.1++z.2.2.2.1),q.bits.length≤w.length := by
  rw [decode_exact dense_TIM_codec.2 _ _ rd]
  rcases z with ⟨n,t,g,J,a,b⟩
  let N := (timField.write (n,t,g,J,a,b)).length
  have len : N=n+1+(uint t.length).length+(t.flatMap Fraction.bits).length+
      (uint g.length).length+(g.flatMap Fraction.bits).length+(uint J.length).length+(J.flatMap Fraction.bits).length+
      a.bits.length+b.bits.length := by
    simp [N,timField,Field.pair,Field.list,unaryField,fracField,unarySize]; omega
  have frac (v : Fraction) (h : v.bits.length≤N) : FitsRat v.value (2*N) :=
    (binary_fraction_height v).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 h))
  change n≤N ∧ FitsRat a.value (2*N) ∧ FitsRat b.value (2*N) ∧ _
  refine ⟨by omega,frac a (by omega),frac b (by omega),?_⟩
  intro q h
  change q∈t++g++J at h
  change q.bits.length≤N
  rcases List.mem_append.mp h with left|v
  · rcases List.mem_append.mp left with l|r
    · have := fraction_in_length _ _ l; omega
    · have := fraction_in_length _ _ r; omega
  · have := fraction_in_length _ _ v; omega

private theorem dense_predicate {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (ok : ℚ→Prop) (zero : ok 0)
    (abs : ∀ q,ok q → ok |q|) (jok : ∀ i j,ok (J i j)) (tok : ∀ i,ok (t i)) (gok : ∀ i,ok (g i)) :
    let p := timListing (anchorJ J g) (anchorT t)
    (∀ v∈p.fields,ok v.1) ∧ ∀ v∈p.bonds,ok v.1 := by
  have af (i : Fin (n+1)) : ok (anchorT t i) := by refine Fin.cases zero (fun i => tok i) i
  have aj (i j : Fin (n+1)) : ok (anchorJ J g i j) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Fin.cases zero (fun j => gok j) j
    · exact Fin.cases zero (fun j => jok i j) j
  constructor
  · intro v hv; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp hv).1; exact abs _ (af i)
  · intro v hv
    obtain ⟨r,rs,vr⟩ := List.mem_flatten.mp hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp rs
    obtain ⟨q,qs,vq⟩ := List.mem_flatten.mp vr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp qs
    split_ifs at vq
    · rw [List.mem_singleton] at vq; subst v; exact aj i j
    · exact False.elim (List.not_mem_nil vq)

theorem tim_input_weighted_size (w : Bits) (z : TIMWire) (A : ℕ) (rd : timField.decode w=some z) (pass : z.admissible A=true) :
    (weightedField.write (boundedTIMWire z.bond z.transverse z.longitudinal z.lower z.upper)).length≤
      timEncodingBound ((1+w.length+A)^2) (2*w.length) := by
  obtain ⟨nN,aa,bb,bit⟩ := tim_input_size_fields w z rd
  simp only [TIMWire.admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  let D := 1+w.length+A
  have one : 1≤D := by unfold D; omega
  have big : A≤D := by unfold D; omega
  have big' : A≤D^2 := by nlinarith [Nat.one_le_pow 2 D (by omega)]
  have nq : z.1+1≤D := by unfold D; omega
  have B (v : Fraction) (mem : v∈z.2.1++z.2.2.1++z.2.2.2.1) :
      |v.value|≤D ∧ FitsRat v.value (2*w.length) := by
    refine ⟨(pass.2 _ mem).trans (Nat.cast_le.mpr big),?_⟩
    exact (binary_fraction_height v).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (bit _ mem)))
  have test (xs : List Fraction) (sub : ∀ q∈xs,q∈z.2.1++z.2.2.1++z.2.2.2.1) (i : ℕ) :
      |readTIMValue xs i|≤D ∧ FitsRat (readTIMValue xs i) (2*w.length) := by
    unfold readTIMValue
    cases h : xs[i]? with
    | none => simp [FitsRat,ratHeight,Nat.one_le_two_pow]
    | some v => exact B v (sub v (List.mem_of_getElem? h))
  have field := test z.2.1 (fun _ h => by simp [h])
  have long := test z.2.2.1 (fun _ h => by simp [h])
  have bond := test z.2.2.2.1 (fun _ h => by simp [h])
  have z0 : FitsRat 0 (2*w.length) := by simp [FitsRat,ratHeight,Nat.one_le_two_pow]
  have aH {q : ℚ} (h : FitsRat q (2*w.length)) : FitsRat |q| (2*w.length) := by
    rcases le_total 0 q with l|r
    · simpa [abs_of_nonneg l] using h
    · simpa [abs_of_nonpos r,FitsRat,ratHeight] using h
  obtain ⟨f,m,fc,mc⟩ := dense_TIM_listing_resources z.bond z.transverse z.longitudinal D nq
    (fun i j => (bond _).1) (fun i => (field i.val).1) (fun i => (long i.val).1)
  obtain ⟨hf,hz⟩ := dense_predicate z.bond z.transverse z.longitudinal (fun q => FitsRat q (2*w.length)) z0
    (fun _ h => aH h) (fun i j => (bond _).2) (fun i => (field i.val).2) (fun i => (long i.val).2)
  have bigger : (D:ℚ)≤(D^2:ℕ) := by exact_mod_cast (show D≤D^2 by nlinarith)
  apply signed_description_encoding _ _ _ _ _ (nq.trans (by exact_mod_cast bigger)) pass.1.2.2.2.1 f m
    (pass.1.2.2.2.2.trans (Nat.cast_le.mpr big')) (fun v h => (fc v h).trans bigger) (fun v h => (mc v h).trans bigger) hf hz aa bb

theorem tim_size_polynomial_eval (A H : ℕ[X]) (n : ℕ) :
    (timWeightSizePoly A H).eval n=timEncodingBound (A.eval n) (H.eval n) := by
  simp [timWeightSizePoly,timEncodingBound,timComponentExponent,timBitBudget,finalTIMQubitBound,
    finalTIMMassBound,transverseWeightBound,mediatorMassBound,mediatorCoefficientBound,mediatorScaleBound]

theorem weight_graph_polynomial_size : ∃ K : ℕ, ∀ w : Bits,
    (linearWeightToGraph w).length≤(linearGraphSizePoly K).eval w.length := by
  let R : ℚ[X] := C 2*X
  let P := occurrenceWirePoly (naturalMajorant R)
  let S := occurrenceTarget twiceLength
  let T := max 1 ⌈S 1⌉₊
  have e : (fun n : ℕ => R.eval (n:ℚ))=twiceLength := by funext n; simp [twiceLength,R]
  obtain ⟨K,first⟩ := corrected_raw_expansion_length (fun n : ℕ => (n:ℚ)) twiceLength 1 (by
    intro n hn; dsimp [twiceLength]; have : (1:ℚ)≤n := by exact_mod_cast hn
    linarith) (fun n => by unfold twiceLength; positivity) (by simp [twiceLength])
  refine ⟨K,?_⟩
  intro w
  let N := w.length
  let v := rawExpansion (fun n : ℕ => (n:ℚ)) twiceLength 1 w
  let start := K*(N+1)^3*(1+3*N)^2
  let z := rawOccurrenceGraph twiceLength v
  let L := P.eval start
  have vle : v.length≤start := by
    have h := first w
    simp only [twiceLength,show ∀ n : ℕ,1+(n:ℚ)+2*n=1+3*n by intro; ring] at h
    exact_mod_cast h
  have zle : z.length≤L := by
    have h := raw_graph_polynomial_size R (by intro n hn; simp [R]; exact_mod_cast (show 1≤2*n by omega))
      (by intro n m hm; simp [R]; exact_mod_cast hm) v
    rw [e] at h
    exact h.trans (nat_poly_mono _ vle)
  have limit : (linearGraphSizePoly K).eval N=40*((T*(1+L)^40)*L)^2+(graphField.write emptyUnitGraph).length := by
    simp [linearGraphSizePoly,N,P,R,T,S,L,start,eval_comp]
  rw [limit]
  change (rawCopies S (copyCount T 40) 1 z).length≤_
  have fall : (2,[],fractionOf 0,fractionOf (⌈1/(1:ℚ)⌉₊:ℕ))=emptyUnitGraph := by norm_num [emptyUnitGraph]
  unfold rawCopies
  cases rd : graphField.decode z with
  | none => simp only [fall]; omega
  | some y =>
    dsimp only
    split_ifs with pass
    · have legal := (graph_check_correct y).mp (Bool.and_eq_true_iff.mp pass).1
      have pos : 0<copyCount T 40 z.length := by unfold copyCount T; positivity
      have length := encoded_replication_size z y _ pos rd legal
      apply length.trans ((Nat.le_add_right ..).trans' ?_)
      unfold copyCount; gcongr
    · simp only [fall]; omega

theorem raw_TIM_graph_polynomial_size (P : ℕ[X]) :
    ∃ B : ℕ[X], ∀ w : Bits, (rawTIMToUnit (fun n => P.eval n) w).length≤B.eval w.length := by
  obtain ⟨K,size⟩ := weight_graph_polynomial_size
  let V := timWeightSizePoly (timDenseParameter P) (2*X)
  let B := (linearGraphSizePoly K).comp V+C (graphField.write emptyUnitGraph).length
  refine ⟨B,?_⟩; intro w
  have formula : B.eval w.length=(linearGraphSizePoly K).eval (V.eval w.length)+(graphField.write emptyUnitGraph).length := by
    simp [B,eval_comp]
  rw [formula]; unfold rawTIMToUnit
  cases read : timField.decode w with
  | none => dsimp only; omega
  | some z =>
    dsimp only
    split_ifs with pass
    · have input := tim_input_weighted_size w z _ read pass
      have eval : V.eval w.length=timEncodingBound ((1+w.length+P.eval w.length)^2) (2*w.length) := by
        simp [V,tim_size_polynomial_eval,timDenseParameter]
      rw [← eval] at input
      exact ((size _).trans (nat_poly_mono _ input)).trans (Nat.le_add_right ..)
    · omega
end HYM072
