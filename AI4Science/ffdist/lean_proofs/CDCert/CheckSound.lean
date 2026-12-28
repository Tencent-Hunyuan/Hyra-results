/- Main soundness theorem of the executable checker. -/
import CDCert.ImplSound
import CDCert.Nodes

open Matrix

namespace CDCert
namespace Cols

variable (C : Cols) (cl : Bool) (W : ℕ) (data : ByteArray)

lemma ite_some {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : (if c then some a else none) = some b) :
    c ∧ a = b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact ⟨hc, Option.some.inj h⟩
  · rw [if_neg hc] at h; exact absurd h (by simp)

mutual
theorem checkNode_sound (hwf : C.WF) (fuel : ℕ) (avail synd logm : Array Bool) (w pos : ℕ)
    (sel : Finset (Fin C.n)) (t : CTrace) (p : ℕ)
    (hdis : Disjoint sel (availSet avail)) (hinv : C.Inv sel avail synd logm)
    (h : checkNode C C.touch cl W data fuel avail synd logm w pos = some (t, p)) :
    C.toMat.nodeOK cl W sel (availSet avail) w t.toTrace := by
  rw [checkNode] at h
  by_cases hpre : preB cl W synd logm w = false
  · rw [if_pos hpre] at h; exact absurd h (by simp)
  rw [if_neg hpre] at h
  simp only [Bool.not_eq_false] at hpre
  have hP := C.pre_of hinv hpre
  split at h
  · exact absurd h (by simp)
  rename_i op p1 _
  by_cases h67 : op = 67
  · -- closed
    rw [if_pos h67] at h
    obtain ⟨hc, h⟩ := ite_some h
    obtain ⟨rfl, -⟩ := Prod.mk.inj h.symm
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨hcl, hs⟩, hl⟩ := hc
    simp only [Bool.not_eq_true'] at hcl hs hl
    refine ⟨hP, hcl, ?_, ?_⟩
    · by_contra hne; rw [(C.any_iff_H hinv).2 hne] at hs; exact absurd hs (by decide)
    · by_contra hne; rw [(C.any_iff_L hinv).2 hne] at hl; exact absurd hl (by decide)
  rw [if_neg h67] at h
  by_cases h87 : op = 87
  · -- budget
    rw [if_pos h87] at h
    obtain ⟨hc, h⟩ := ite_some h
    obtain ⟨rfl, -⟩ := Prod.mk.inj h.symm
    rw [Bool.and_eq_true] at hc
    exact ⟨hP, (C.any_iff_H hinv).1 hc.1, of_decide_eq_true hc.2⟩
  rw [if_neg h87] at h
  by_cases h68 : op = 68
  · -- dead
    rw [if_pos h68] at h
    split at h
    · exact absurd h (by simp)
    rename_i d p2 _
    obtain ⟨hd, h⟩ := ite_some h
    obtain ⟨rfl, -⟩ := Prod.mk.inj h.symm
    rw [Bool.and_eq_true] at hd
    refine ⟨hP, (C.odd_iff hinv d).1 hd.1, ?_⟩
    rw [← C.nbrsI_eq]; exact List.isEmpty_iff.mp hd.2
  rw [if_neg h68] at h
  by_cases h80 : op = 80
  · -- pack
    rw [if_pos h80] at h
    split at h
    · exact absurd h (by simp)
    split at h
    · exact absurd h (by simp)
    rename_i ds p3 _
    obtain ⟨hpk, h⟩ := ite_some h
    obtain ⟨rfl, -⟩ := Prod.mk.inj h.symm
    unfold packB at hpk
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hpk
    obtain ⟨⟨⟨hlen, hnd⟩, hodd⟩, hpw⟩ := hpk
    refine ⟨hP, of_decide_eq_true hlen, of_decide_eq_true hnd,
      fun d hd => (C.odd_iff hinv d).1 (List.all_eq_true.mp hodd d hd), ?_⟩
    have hnd2 := (List.nodup_flatMap.mp (nodupFin_sound _ hpw)).2
    refine hnd2.imp ?_
    intro a b hab c hca hcb
    rw [← C.nbrsI_eq] at hca hcb
    exact hab hca hcb
  rw [if_neg h80] at h
  by_cases h66 : op = 66
  · -- branch
    rw [if_pos h66] at h
    split at h
    · exact absurd h (by simp)
    rename_i d p2 _
    by_cases hb : (synd.any id && decide (w < W) && decide (d < C.m) && synd.getD d false &&
        !(nbrsI C C.touch avail d).isEmpty) = true
    swap
    · rw [if_neg hb] at h; exact absurd h (by simp)
    rw [if_pos hb] at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨hany, hwW⟩, hdm⟩, hsd⟩, hne⟩ := hb
    split at h
    · exact absurd h (by simp)
    rename_i f
    split at h
    · exact absurd h (by simp)
    rename_i ts p3 hk
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h).symm
    have hodd : C.toMat.odd sel d := (C.odd_iff hinv d).1 (by rw [hdm, hsd]; rfl)
    rw [C.nbrsI_eq] at hk hne
    refine ⟨hP, (C.any_iff_H hinv).1 hany, of_decide_eq_true hwW, hodd, ?_, ?_⟩
    · intro h0; simp [h0] at hne; exact hne rfl
    · exact checkKids_sound hwf f avail synd logm w _ p2 sel ts p3 hdis hinv
        (C.toMat.nbrs_nodup _ d) (fun c hc => ((C.toMat.mem_nbrs).1 hc).2.1) hk
  rw [if_neg h66] at h
  exact absurd h (by simp)
termination_by (fuel, 0)

theorem checkKids_sound (hwf : C.WF) (fuel : ℕ) (avail synd logm : Array Bool) (w : ℕ)
    (cs : List (Fin C.n)) (pos : ℕ) (sel : Finset (Fin C.n)) (ts : List CTrace) (p : ℕ)
    (hdis : Disjoint sel (availSet avail)) (hinv : C.Inv sel avail synd logm)
    (hnd : cs.Nodup) (hav : ∀ c ∈ cs, c ∈ (availSet avail : Finset (Fin C.n)))
    (h : checkKids C C.touch cl W data fuel avail synd logm w cs pos = some (ts, p)) :
    C.toMat.kidsOK cl W sel (availSet avail) w cs (CTrace.toTraceList ts) := by
  match cs, h with
  | [], h =>
    rw [checkKids] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h).symm
    trivial
  | c :: cs, h =>
    rw [checkKids] at h
    split at h
    · exact absurd h (by simp)
    rename_i t p' hchild
    split at h
    · exact absurd h (by simp)
    rename_i ts' p'' hrest
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h).symm
    have hcav := hav c (List.mem_cons_self ..)
    have hcsel : c ∉ sel := fun hc => Finset.disjoint_left.mp hdis hc hcav
    have hsize : avail.size = C.n := hinv.1
    have hset := C.availSet_set hsize c
    have hset' : (availSet (avail.setIfInBounds c.val false) : Finset (Fin C.toMat.n)) =
        (availSet avail : Finset (Fin C.toMat.n)).erase c := hset
    have hsize' : (avail.setIfInBounds c.val false).size = C.n := by
      rw [Array.size_setIfInBounds, hsize]
    have hdis' : Disjoint sel (availSet (avail.setIfInBounds c.val false)) := by
      rw [hset]; exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdis
    have hnd' := List.nodup_cons.mp hnd
    constructor
    · have := checkNode_sound hwf fuel (avail.setIfInBounds c.val false) _ _ (w + 1) pos (insert c sel) t p'
        (by
          rw [hset, Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase c _, Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdis⟩)
        (C.Inv_insert hwf hcsel hinv _ hsize') hchild
      rw [hset'] at this; exact this
    · have := checkKids_sound hwf fuel (avail.setIfInBounds c.val false) synd logm w cs p' sel ts' p''
        hdis' ⟨hsize', hinv.2⟩ hnd'.2
        (fun x hx => by
          rw [hset, Finset.mem_erase]
          exact ⟨fun h => hnd'.1 (h ▸ hx), hav x (List.mem_cons_of_mem _ hx)⟩)
        hrest
      rw [hset'] at this; exact this
termination_by (fuel, cs.length + 1)
end

end Cols
end CDCert

namespace CDCert
namespace Cols

variable (C : Cols)

lemma Inv_empty : C.Inv ∅ (Array.replicate C.n false) (Array.replicate C.m false) (Array.replicate C.k false) := by
  refine ⟨Array.size_replicate, Array.size_replicate, Array.size_replicate, fun d => ?_, fun j => ?_⟩
  · have : ind (∅ : Finset (Fin C.n)) = 0 := by funext c; simp [ind]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    erw [this]
    simp only [d.2, ↓reduceIte, Option.getD_some]
    show false = decide ((C.toMat.H *ᵥ (0 : Fin C.toMat.n → ZMod 2)) d ≠ 0)
    rw [Matrix.mulVec_zero]; simp; rfl
  · have : ind (∅ : Finset (Fin C.n)) = 0 := by funext c; simp [ind]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    erw [this]
    simp only [j.2, ↓reduceIte, Option.getD_some]
    show false = decide ((C.toMat.L *ᵥ (0 : Fin C.toMat.n → ZMod 2)) j ≠ 0)
    rw [Matrix.mulVec_zero]; simp; rfl

/-- **Soundness of the executable chunk checker.** If `checkChunk` accepts the record stream of root `r`,
then an accepted proof tree exists for `r` under the frozen semantics (for the matrix the file denotes). -/
theorem checkChunk_sound (cl : Bool) (W : ℕ) (data : ByteArray) (hwf : C.WF) (keys : Array ℕ) (r : Fin C.n)
    (pos : ℕ) (t : CTrace) (p : ℕ) (h : checkChunk C C.touch cl W data keys r pos = some (t, p)) :
    C.toMat.chunkOK cl W (fun c => keys.getD c.val 0) r t.toTrace := by
  unfold checkChunk at h
  set avail := Array.ofFn (fun c : Fin C.n => decide (c ≠ r ∧ keys.getD r.val 0 ≤ keys.getD c.val 0))
  have hsz : avail.size = C.n := Array.size_ofFn
  have hmem : ∀ c : Fin C.n, c ∈ (availSet avail : Finset (Fin C.n)) ↔
      (c ≠ r ∧ keys.getD r.val 0 ≤ keys.getD c.val 0) := by
    intro c
    simp only [availSet, Finset.mem_filter, Finset.mem_univ, true_and, avail,
      Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp [c.2]
  have hroot : ∀ c : Fin C.toMat.n, c ∈ C.toMat.rootAvail (fun c => keys.getD c.val 0) r ↔
      (c ≠ r ∧ keys.getD r.val 0 ≤ keys.getD c.val 0) := by
    intro c; unfold Mat.rootAvail; simp
  have hinv0 := C.Inv_empty
  have hinv : C.Inv {r} avail (toggle (Array.replicate C.m false) (C.supp.getD r.val []))
      (toggle (Array.replicate C.k false) (C.lab.getD r.val [])) := by
    have := C.Inv_insert hwf (Finset.notMem_empty r) hinv0 avail hsz
    simpa using this
  have hdis : Disjoint ({r} : Finset (Fin C.n)) (availSet avail) := by
    rw [Finset.disjoint_singleton_left]; intro hr; exact ((hmem r).1 hr).1 rfl
  have := checkNode_sound C cl W data hwf W avail _ _ 1 pos {r} t p hdis hinv h
  unfold Mat.chunkOK
  have hav' : (availSet avail : Finset (Fin C.toMat.n)) = C.toMat.rootAvail (fun c => keys.getD c.val 0) r :=
    Finset.ext (fun c => (hmem c).trans (hroot c).symm)
  rw [hav'] at this
  exact this

end Cols
end CDCert
