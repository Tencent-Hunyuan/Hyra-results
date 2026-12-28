/- Soundness of the executable checker (`checkChunk`) against the frozen semantics. -/
import CDCert.Impl

open Matrix

namespace CDCert

lemma getD_modify_not (a : Array Bool) (d x : ℕ) (hd : d < a.size) :
    (a.modify d not).getD x false = if d = x then !(a.getD x false) else a.getD x false := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  split
  · subst_vars; rw [Array.getElem?_eq_getElem hd]; rfl
  · rfl

lemma size_toggle (a : Array Bool) (l : List ℕ) : (toggle a l).size = a.size := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => simp only [toggle, List.foldl_cons] at ih ⊢; rw [ih, Array.size_modify]

lemma getD_toggle (l : List ℕ) : ∀ (a : Array Bool), l.Nodup → (∀ d ∈ l, d < a.size) → ∀ x,
    (toggle a l).getD x false = xor (a.getD x false) (decide (x ∈ l)) := by
  induction l with
  | nil => intro a _ _ x; simp [toggle]
  | cons d l ih =>
    intro a hnd hlt x
    have hd : d < a.size := hlt d (List.mem_cons_self ..)
    have h' := ih (a.modify d not) (List.nodup_cons.mp hnd).2
      (fun e he => by rw [Array.size_modify]; exact hlt e (List.mem_cons_of_mem _ he)) x
    simp only [toggle, List.foldl_cons] at h' ⊢
    rw [h', getD_modify_not a d x hd]
    by_cases hx : d = x
    · subst hx
      have : d ∉ l := (List.nodup_cons.mp hnd).1
      simp [this]
    · simp [hx, Ne.symm hx]

lemma nodupFinGo_sound {n : ℕ} : ∀ (l : List (Fin n)) (seen : Array Bool), seen.size = n →
    nodupFinGo l seen = true → l.Nodup ∧ ∀ c ∈ l, seen.getD c.val false = false
  | [], _, _, _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | c :: cs, seen, hs, h => by
    simp only [nodupFinGo, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hs' : (seen.setIfInBounds c.val true).size = n := by rw [Array.size_setIfInBounds, hs]
    obtain ⟨hnd, hall⟩ := nodupFinGo_sound cs _ hs' h.2
    have hget : ∀ x : Fin n, (seen.setIfInBounds c.val true).getD x.val false =
        if c.val = x.val then true else seen.getD x.val false := by
      intro x
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases hx : c.val = x.val
      · simp [hx, hs, x.2]
      · simp [hx]
    refine ⟨List.nodup_cons.mpr ⟨fun hc => ?_, hnd⟩, fun x hx => ?_⟩
    · have := hall c hc; rw [hget c] at this; simp at this
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · have := hall x hx; rw [hget x] at this
        by_cases hcx : c.val = x.val
        · simp [hcx] at this
        · simpa [hcx] using this

lemma nodupFin_sound {n : ℕ} (l : List (Fin n)) (h : nodupFin l = true) : l.Nodup :=
  (nodupFinGo_sound l _ Array.size_replicate h).1

namespace Cols
variable (C : Cols)

lemma H_eq (d : Fin C.m) (c : Fin C.n) : C.toMat.H d c = if d.val ∈ C.supp.getD c.val [] then 1 else 0 := rfl
lemma L_eq (j : Fin C.k) (c : Fin C.n) : C.toMat.L j c = if j.val ∈ C.lab.getD c.val [] then 1 else 0 := rfl

/-- Invariant linking the state arrays to the selected set. -/
def Inv (sel : Finset (Fin C.n)) (avail synd logm : Array Bool) : Prop :=
  avail.size = C.n ∧ synd.size = C.m ∧ logm.size = C.k ∧
  (∀ d : Fin C.m, synd.getD d.val false = decide ((C.toMat.H *ᵥ ind sel) d ≠ 0)) ∧
  (∀ j : Fin C.k, logm.getD j.val false = decide ((C.toMat.L *ᵥ ind sel) j ≠ 0))

lemma zmod2_add_ne (a b : ZMod 2) : decide (a + b ≠ 0) = xor (decide (a ≠ 0)) (decide (b ≠ 0)) := by
  fin_cases a <;> fin_cases b <;> rfl

lemma ite_ne (p : Prop) [Decidable p] : decide ((if p then (1 : ZMod 2) else 0) ≠ 0) = decide p := by
  by_cases h : p <;> simp [h]

lemma mulVec_ind_insert {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) {sel : Finset (Fin n)} {c : Fin n}
    (hc : c ∉ sel) (d : Fin m) : (H *ᵥ ind (insert c sel)) d = H d c + (H *ᵥ ind sel) d := by
  rw [mulVec_ind, mulVec_ind, Finset.sum_insert hc]

/-- Selecting a new column toggles exactly its detectors and logicals. -/
lemma Inv_insert (hwf : C.WF) {sel : Finset (Fin C.n)} {avail synd logm : Array Bool} {c : Fin C.n}
    (hc : c ∉ sel) (h : C.Inv sel avail synd logm) (avail' : Array Bool) (ha' : avail'.size = C.n) :
    C.Inv (insert c sel) avail' (toggle synd (C.supp.getD c.val [])) (toggle logm (C.lab.getD c.val [])) := by
  obtain ⟨_, hs, hl, hsyn, hlog⟩ := h
  obtain ⟨_, _, hsupp, hlab⟩ := hwf
  refine ⟨ha', by rw [size_toggle, hs], by rw [size_toggle, hl], fun d => ?_, fun j => ?_⟩
  · rw [getD_toggle _ _ (hsupp c c.2).1 (fun e he => hs ▸ (hsupp c c.2).2 e he), hsyn d]
    have e1 := mulVec_ind_insert (C.toMat.H) (sel := sel) (c := c) hc d
    erw [e1, zmod2_add_ne, H_eq, ite_ne]
    cases decide (d.val ∈ C.supp.getD c.val []) <;> cases decide ((C.toMat.H *ᵥ ind sel) d ≠ 0) <;> rfl
  · rw [getD_toggle _ _ (hlab c c.2).1 (fun e he => hl ▸ (hlab c c.2).2 e he), hlog j]
    have e1 := mulVec_ind_insert (C.toMat.L) (sel := sel) (c := c) hc j
    erw [e1, zmod2_add_ne, L_eq, ite_ne]
    cases decide (j.val ∈ C.lab.getD c.val []) <;> cases decide ((C.toMat.L *ᵥ ind sel) j ≠ 0) <;> rfl

lemma any_iff_H {sel : Finset (Fin C.n)} {avail synd logm : Array Bool} (h : C.Inv sel avail synd logm) :
    synd.any id = true ↔ C.toMat.H *ᵥ ind sel ≠ 0 := by
  obtain ⟨_, hs, _, hsyn, _⟩ := h
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hv⟩ hz
    have := hsyn ⟨i, hs ▸ hi⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] at this
    simp only [id] at hv
    rw [hv, hz] at this; exact (of_decide_eq_true this.symm) rfl
  · intro hne
    obtain ⟨d, hd⟩ := Function.ne_iff.mp hne
    have := hsyn d
    have hd' : d.val < synd.size := by rw [hs]; exact d.2
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hd'] at this
    refine ⟨d.val, hd', ?_⟩
    simp only [Option.getD_some] at this
    simp only [id, this]
    exact decide_eq_true (by simpa using hd)

lemma any_iff_L {sel : Finset (Fin C.n)} {avail synd logm : Array Bool} (h : C.Inv sel avail synd logm) :
    logm.any id = true ↔ C.toMat.L *ᵥ ind sel ≠ 0 := by
  obtain ⟨_, _, hl, _, hlog⟩ := h
  rw [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hv⟩ hz
    have := hlog ⟨i, hl ▸ hi⟩
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] at this
    simp only [id] at hv
    rw [hv, hz] at this; exact (of_decide_eq_true this.symm) rfl
  · intro hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have := hlog j
    have hj' : j.val < logm.size := by rw [hl]; exact j.2
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj'] at this
    refine ⟨j.val, hj', ?_⟩
    simp only [Option.getD_some] at this
    simp only [id, this]
    exact decide_eq_true (by simpa using hj)

lemma odd_iff {sel : Finset (Fin C.n)} {avail synd logm : Array Bool} (h : C.Inv sel avail synd logm) (d : ℕ) :
    (decide (d < C.m) && synd.getD d false) = true ↔ C.toMat.odd sel d := by
  obtain ⟨_, _, _, hsyn, _⟩ := h
  constructor
  · intro hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    refine ⟨hb.1, ?_⟩
    have h2 := hb.2
    have := hsyn ⟨d, hb.1⟩
    simp only at this
    rw [this] at h2
    exact of_decide_eq_true h2
  · rintro ⟨hd, hne⟩
    have := hsyn ⟨d, hd⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hd, by rw [this]; exact decide_eq_true hne⟩

lemma nbrsI_eq (avail : Array Bool) (d : ℕ) :
    nbrsI C C.touch avail d = C.toMat.nbrs (availSet avail) d := by
  unfold nbrsI Mat.nbrs Cols.touch
  by_cases hd : d < C.m
  · have hd' : d < C.toMat.m := hd
    rw [dif_pos hd', Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp only [dif_pos hd, Option.getD_some, List.filter_filter]
    apply List.filter_congr
    intro c _
    simp only [availSet, Finset.mem_filter, Finset.mem_univ, true_and]
    show _ = decide (_ ∧ (if d ∈ C.supp.getD c.val [] then (1 : ZMod 2) else 0) = 1)
    by_cases h1 : avail.getD c.val false = true <;> by_cases h2 : d ∈ C.supp.getD c.val [] <;> simp [h1]
  · have hd' : ¬ d < C.toMat.m := hd
    rw [dif_neg hd', Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp [dif_neg hd]
    rfl

lemma availSet_set {avail : Array Bool} (ha : avail.size = C.n) (c : Fin C.n) :
    (availSet (avail.setIfInBounds c.val false) : Finset (Fin C.n)) = (availSet avail).erase c := by
  ext x
  simp only [availSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hx : c.val = x.val
  · have : c = x := Fin.ext hx
    subst this
    simp [ha]
  · have : x ≠ c := fun h => hx (h ▸ rfl)
    simp [hx, this]

lemma pre_of {sel : Finset (Fin C.n)} {avail synd logm : Array Bool} (h : C.Inv sel avail synd logm)
    {cl : Bool} {W w : ℕ} (hb : preB cl W synd logm w = true) : C.toMat.pre cl W sel w := by
  unfold preB at hb
  unfold Mat.pre
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  refine ⟨h1, h2, ?_⟩
  cases cl
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h3 ⊢
    rcases h3 with h3 | h3
    · exact Or.inl ((C.any_iff_H h).1 h3)
    · right; by_contra hne; have := (C.any_iff_L h).2 hne; rw [h3] at this; exact Bool.false_ne_true this
  · simp only [↓reduceIte] at h3 ⊢
    exact (C.any_iff_H h).1 h3

end Cols
end CDCert
