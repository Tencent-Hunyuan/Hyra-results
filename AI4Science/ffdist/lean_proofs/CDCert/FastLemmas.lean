/- Lemmas for the option-A proofs (ByteArray state, masks, flips). -/
import CDCert.FastSpec
import CDCert.ImplSound

open Matrix

namespace CDCert
namespace Fast

/-! ### ByteArray -/

lemma bget_eq (s : ByteArray) (j : ℕ) : s.get! j = s.data.getD j 0 := by
  cases s; simp [ByteArray.get!, Array.getElem!_eq_getD]; rfl

@[simp] lemma bsize_set (s : ByteArray) (i : ℕ) (v : UInt8) : (s.set! i v).size = s.size := by
  cases s; simp [ByteArray.set!, ByteArray.size, Array.set!_eq_setIfInBounds]

lemma bget_set (s : ByteArray) (i j : ℕ) (v : UInt8) (hi : i < s.size) :
    (s.set! i v).get! j = if i = j then v else s.get! j := by
  obtain ⟨d⟩ := s
  simp only [ByteArray.size] at hi
  simp only [ByteArray.set!, bget_eq, Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; simp [hi]
  · simp [h]

lemma bget_out (s : ByteArray) (j : ℕ) (hj : s.size ≤ j) : s.get! j = 0 := by
  obtain ⟨d⟩ := s
  simp only [ByteArray.size] at hj
  simp [bget_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hj]

lemma bext (s t : ByteArray) (hs : s.size = t.size) (h : ∀ j < s.size, s.get! j = t.get! j) : s = t := by
  obtain ⟨a⟩ := s; obtain ⟨b⟩ := t
  simp only [ByteArray.size] at hs h
  congr 1
  apply Array.ext hs
  intro j h1 h2
  have := h j h1
  simp only [bget_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

/-! ### Logical masks -/

lemma testBit_maskOf (l : List ℕ) (j : ℕ) : (maskOf l).testBit j = decide (j ∈ l) := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih =>
    simp only [maskOf, Nat.testBit_or, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, List.mem_cons]
    by_cases h : j = a
    · subst h; simp
    · simp [h, Ne.symm h]

lemma maskOf_lt (l : List ℕ) (k : ℕ) (h : ∀ j ∈ l, j < k) : maskOf l < 2 ^ k := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih =>
    simp only [maskOf]
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (h a (List.mem_cons_self ..))
    · exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))


/-! ### Flipping detectors -/

lemma flipDets_size (l : List ℕ) : ∀ (s : ByteArray) (o : ℕ), (flipDets l s o).1.size = s.size := by
  induction l with
  | nil => intro s o; rfl
  | cons d l ih => intro s o; simp only [flipDets]; rw [ih, bsize_set]

lemma flipDets_get (l : List ℕ) : ∀ (s : ByteArray) (o : ℕ), l.Nodup → (∀ d ∈ l, d < s.size) → ∀ x,
    (flipDets l s o).1.get! x = if x ∈ l then 1 - s.get! x else s.get! x := by
  induction l with
  | nil => intro s o _ _ x; simp [flipDets]
  | cons d l ih =>
    intro s o hnd hlt x
    have hd : d < s.size := hlt d (List.mem_cons_self ..)
    simp only [flipDets]
    rw [ih _ _ (List.nodup_cons.mp hnd).2 (fun e he => by rw [bsize_set]; exact hlt e (List.mem_cons_of_mem _ he))]
    rw [bget_set _ _ _ _ hd]
    by_cases hx : x = d
    · subst hx; have : x ∉ l := (List.nodup_cons.mp hnd).1; simp [this]
    · simp [hx, Ne.symm hx]

lemma flipDets_odd (l : List ℕ) : ∀ (s : ByteArray) (o : ℕ), l.Nodup → (∀ d ∈ l, d < s.size) →
    (∀ d ∈ l, s.get! d = 0 ∨ s.get! d = 1) → (l.filter (fun d => s.get! d = 1)).length ≤ o →
    (flipDets l s o).2 + (l.filter (fun d => s.get! d = 1)).length = o + (l.filter (fun d => s.get! d = 0)).length := by
  induction l with
  | nil => intro s o _ _ _ _; simp [flipDets]
  | cons d l ih =>
    intro s o hnd hlt h01 hle
    have hd : d < s.size := hlt d (List.mem_cons_self ..)
    have hdl : d ∉ l := (List.nodup_cons.mp hnd).1
    simp only [flipDets]
    -- on the tail, the updated array agrees with s
    have hagree : ∀ e ∈ l, (s.set! d (1 - s.get! d)).get! e = s.get! e := by
      intro e he; rw [bget_set _ _ _ _ hd]; have : d ≠ e := fun h => hdl (h ▸ he); simp [this]
    have hf1 : (l.filter (fun e => (s.set! d (1 - s.get! d)).get! e = 1)) = l.filter (fun e => s.get! e = 1) :=
      List.filter_congr (fun e he => by rw [hagree e he])
    have hf0 : (l.filter (fun e => (s.set! d (1 - s.get! d)).get! e = 0)) = l.filter (fun e => s.get! e = 0) :=
      List.filter_congr (fun e he => by rw [hagree e he])
    have hrest := ih (s.set! d (1 - s.get! d)) (if s.get! d == 0 then o + 1 else o - 1) (List.nodup_cons.mp hnd).2
      (fun e he => by rw [bsize_set]; exact hlt e (List.mem_cons_of_mem _ he))
      (fun e he => by rw [hagree e he]; exact h01 e (List.mem_cons_of_mem _ he))
    rw [hf1, hf0] at hrest
    set s' := s.set! d (1 - s.get! d)
    set o' := (if s.get! d == 0 then o + 1 else o - 1) with ho'
    have e1 : ((d :: l).filter (fun e => s.get! e = 1)).length =
        (if s.get! d = 1 then 1 else 0) + (l.filter (fun e => s.get! e = 1)).length := by
      by_cases h : s.get! d = 1 <;> simp [List.filter_cons, h]; omega
    have e0 : ((d :: l).filter (fun e => s.get! e = 0)).length =
        (if s.get! d = 0 then 1 else 0) + (l.filter (fun e => s.get! e = 0)).length := by
      by_cases h : s.get! d = 0 <;> simp [List.filter_cons, h]; omega
    rw [e1] at hle ⊢; rw [e0]
    rcases h01 d (List.mem_cons_self ..) with h0 | h1
    · have ho : o' = o + 1 := by rw [ho', h0]; rfl
      have c1 : (if s.get! d = 1 then 1 else 0) = 0 := by rw [if_neg]; rw [h0]; decide
      have c0 : (if s.get! d = 0 then 1 else 0) = 1 := by rw [if_pos h0]
      rw [ho] at hrest ⊢; rw [c1] at hle ⊢; rw [c0]
      have := hrest (by omega); omega
    · have ho : o' = o - 1 := by rw [ho', h1]; rfl
      have c1 : (if s.get! d = 1 then 1 else 0) = 1 := by rw [if_pos h1]
      have c0 : (if s.get! d = 0 then 1 else 0) = 0 := by rw [if_neg]; rw [h1]; decide
      rw [ho] at hrest ⊢; rw [c1] at hle ⊢; rw [c0]
      have := hrest (by omega); omega


/-! ### Lists of indices as finsets -/

lemma len_filter_eq_card {m : ℕ} (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < m) (P : ℕ → Prop) [DecidablePred P] :
    (l.filter (fun x => decide (P x))).length = (Finset.univ.filter (fun d : Fin m => d.val ∈ l ∧ P d.val)).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  symm
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [hx.1, hx.2]
  · intro a _ b _ h; exact Fin.ext h
  · intro y hy
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
    exact ⟨⟨y, hlt y hy.1⟩, by simp [hy.1, hy.2], rfl⟩

lemma card_symmDiff_eq {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + (A ∩ B).card = A.card + (B \ A).card := by
  have hd : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
  have := Finset.card_sdiff_add_card_inter A B
  omega

/-! ### Representation under a flip -/

section
variable (C : Cols)

@[simp] lemma ofCols_supp : (ofCols C).supp = C.supp := rfl
@[simp] lemma ofCols_m : (ofCols C).m = C.m := rfl
@[simp] lemma ofCols_n : (ofCols C).n = C.n := rfl

lemma ofCols_lab (hwf : C.WF) (c : ℕ) (hc : c < C.n) : (ofCols C).lab.getD c 0 = maskOf (C.lab.getD c []) := by
  have hs : c < C.lab.size := by rw [hwf.2.1]; exact hc
  simp [ofCols, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hs]

end


section
variable (C : Cols)

lemma flip_eq (c : ℕ) (st : St) : flip (ofCols C) c st =
    ⟨st.avail, (flipDets (C.supp.getD c []) st.synd st.odd).1, st.seen, (flipDets (C.supp.getD c []) st.synd st.odd).2,
      st.logm ^^^ (ofCols C).lab.getD c 0, st.pos, st.nodes⟩ := by
  cases st; rfl

/-- ZMod 2 / UInt8 bookkeeping for one detector under a flip. -/
lemma flip_byte (inl : Prop) [Decidable inl] (a : ZMod 2) :
    (if inl then 1 - (if a ≠ 0 then (1 : UInt8) else 0) else (if a ≠ 0 then 1 else 0)) =
      (if (if inl then (1 : ZMod 2) else 0) + a ≠ 0 then 1 else 0) := by
  by_cases h : inl
  · rw [if_pos h, if_pos h]; fin_cases a <;> decide
  · rw [if_neg h, if_neg h]; fin_cases a <;> decide

/-- Flip of column c, in relational form: any `sel'` whose syndrome and logical effect differ from `sel`'s by
column c (adding or removing c). -/
lemma flip_rep_gen (hwf : C.WF) {sel sel' avail : Finset (Fin C.n)} {st : St} (c : Fin C.n)
    (hH : ∀ d : Fin C.m, (C.toMat.H *ᵥ ind sel') d = (if d.val ∈ C.supp.getD c.val [] then 1 else 0) + (C.toMat.H *ᵥ ind sel) d)
    (hL : ∀ j : Fin C.k, (C.toMat.L *ᵥ ind sel') j = (if j.val ∈ C.lab.getD c.val [] then 1 else 0) + (C.toMat.L *ᵥ ind sel) j)
    (h : Rep C sel avail st) : Rep C sel' avail (flip (ofCols C) c st) := by
  obtain ⟨hsa, hss, hse, hav, hsy, hodd, hlog, hlb, hsn⟩ := h
  obtain ⟨hnd, hlt⟩ := hwf.2.2.1 c.val c.2
  set l := C.supp.getD c.val []
  have hlt' : ∀ d ∈ l, d < st.synd.size := fun d hd => hss ▸ hlt d hd
  rw [flip_eq]
  refine ⟨hsa, by rw [flipDets_size, hss], hse, hav, fun d => ?_, ?_, fun j => ?_, ?_, hsn⟩
  · -- syndrome bytes
    rw [flipDets_get _ _ _ hnd hlt', hsy d]; erw [hH d]
    exact flip_byte _ _
  · -- odd counter
    set A := Finset.univ.filter (fun d : Fin C.m => (C.toMat.H *ᵥ ind sel) d ≠ 0)
    set B := Finset.univ.filter (fun d : Fin C.m => d.val ∈ l)
    have hN : Finset.univ.filter (fun d : Fin C.m => (C.toMat.H *ᵥ ind sel') d ≠ 0) = symmDiff A B := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, A, B]; erw [hH d]
      generalize (C.toMat.H *ᵥ ind sel) d = a
      by_cases h : d.val ∈ l <;> simp only [h, ↓reduceIte] <;> fin_cases a <;> simp (config := {decide := true}) <;> (try rfl) <;> (try exact one_ne_zero)
    have h01 : ∀ d ∈ l, st.synd.get! d = 0 ∨ st.synd.get! d = 1 := by
      intro d hd; have := hsy ⟨d, hlt d hd⟩; simp only at this; rw [this]; split <;> simp
    have hones : (l.filter (fun d => st.synd.get! d = 1)).length = (A ∩ B).card := by
      rw [len_filter_eq_card (m := C.m) l hnd hlt (fun d => st.synd.get! d = 1)]
      congr 1; ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, A, B, hsy d]
      by_cases ha : (C.toMat.H *ᵥ ind sel) d ≠ 0 <;> simp [ha] <;> tauto
    have hzeros : (l.filter (fun d => st.synd.get! d = 0)).length = (B \ A).card := by
      rw [len_filter_eq_card (m := C.m) l hnd hlt (fun d => st.synd.get! d = 0)]
      congr 1; ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, A, B, hsy d]
      by_cases ha : (C.toMat.H *ᵥ ind sel) d ≠ 0 <;> simp [ha] <;> tauto
    have hle : (l.filter (fun d => st.synd.get! d = 1)).length ≤ st.odd := by
      rw [hones, hodd]; exact Finset.card_le_card Finset.inter_subset_left
    have key := flipDets_odd l st.synd st.odd hnd hlt' h01 hle
    rw [hones, hzeros] at key
    show (flipDets l st.synd st.odd).2 = _
    erw [hN]
    have := card_symmDiff_eq A B
    omega
  · -- logical mask bits
    rw [Nat.testBit_xor, hlog j, ofCols_lab C hwf c.val c.2, testBit_maskOf]; erw [hL j]
    generalize (C.toMat.L *ᵥ ind sel) j = a
    by_cases h : j.val ∈ C.lab.getD c.val [] <;> simp only [h, ↓reduceIte, decide_true, decide_false] <;>
      fin_cases a <;> simp (config := {decide := true}) <;> (try rfl) <;> (try exact one_ne_zero)
  · rw [ofCols_lab C hwf c.val c.2]
    exact Nat.xor_lt_two_pow hlb (maskOf_lt _ _ (hwf.2.2.2 c.val c.2).2)

lemma zmod2_swap (a b x : ZMod 2) (h : a = x + b) : b = x + a := by
  subst h
  have key : ∀ x b : ZMod 2, b = x + (x + b) := by decide
  exact key x b

lemma flip_rep (hwf : C.WF) {sel avail : Finset (Fin C.n)} {st : St} (c : Fin C.n) (hc : c ∉ sel)
    (h : Rep C sel avail st) : Rep C (insert c sel) avail (flip (ofCols C) c st) := by
  apply flip_rep_gen C hwf c _ _ h
  · intro d; have := Cols.mulVec_ind_insert C.toMat.H (sel := sel) (c := c) hc d; rw [Cols.H_eq] at this; exact this
  · intro j; have := Cols.mulVec_ind_insert C.toMat.L (sel := sel) (c := c) hc j; rw [Cols.L_eq] at this; exact this

lemma flip_unrep (hwf : C.WF) {sel avail : Finset (Fin C.n)} {st : St} (c : Fin C.n) (hc : c ∉ sel)
    (h : Rep C (insert c sel) avail st) : Rep C sel avail (flip (ofCols C) c st) := by
  apply flip_rep_gen C hwf c _ _ h
  · intro d; have := Cols.mulVec_ind_insert C.toMat.H (sel := sel) (c := c) hc d; rw [Cols.H_eq] at this
    exact zmod2_swap _ _ _ this
  · intro j; have := Cols.mulVec_ind_insert C.toMat.L (sel := sel) (c := c) hc j; rw [Cols.L_eq] at this
    exact zmod2_swap _ _ _ this

end

end Fast
end CDCert
