/- X1/X2 support: the L1 executable state against FastSpec's `Rep`; the EMIT image. -/
import TwoLevel.ExecSpec
import TwoLevel.ExecS0
import CDCert.FastMain

open Matrix

namespace CDCert.TwoLevel
open CDCert CDCert.Fast Exec

/-- The FastCore part of an L1 state. -/
def proj (st : St1) : Fast.St := ⟨st.avail, st.synd, st.seen, st.odd, st.logm, st.pos, st.nodes⟩

section
variable (M : Mx)

lemma proj_sel1 (c : ℕ) (st : St1) : proj (sel1 M c st) = flip M c (setAvail c 0 (proj st)) := by
  cases st; rfl
lemma sel1_chosen (c : ℕ) (st : St1) : (sel1 M c st).chosen = c :: st.chosen := by cases st; rfl
lemma sel1_cuts (c : ℕ) (st : St1) : (sel1 M c st).cuts = st.cuts := by cases st; rfl
lemma proj_desel1 (c : ℕ) (st : St1) : proj (desel1 M c st) = flip M c (proj st) := by cases st; rfl
lemma desel1_chosen (c : ℕ) (st : St1) : (desel1 M c st).chosen = st.chosen.tail := by cases st; rfl
lemma desel1_cuts (c : ℕ) (st : St1) : (desel1 M c st).cuts = st.cuts := by cases st; rfl

lemma proj_restore1 : ∀ (cs : List ℕ) (st : St1), proj (restore1 cs st) = restoreAvail cs (proj st) ∧
    (restore1 cs st).chosen = st.chosen ∧ (restore1 cs st).cuts = st.cuts := by
  intro cs
  induction cs with
  | nil => intro st; exact ⟨rfl, rfl, rfl⟩
  | cons c cs ih =>
    intro st
    obtain ⟨h1, h2, h3⟩ := ih { st with avail := st.avail.set! c 1 }
    refine ⟨?_, h2, h3⟩
    rw [restore1, h1]
    rfl

lemma proj_bump1 (st : St1) : proj (bump1 st) = bump (proj st) := by cases st; rfl
lemma proj_setPos1 (p : ℕ) (st : St1) : proj (setPos1 p st) = setPos p (proj st) := by cases st; rfl

lemma pack1_spec (ds : List ℕ) (st st' : St1) (h : pack1 M ds st = some st') :
    packOK M ds (proj st) = some (proj st') ∧ st'.chosen = st.chosen ∧ st'.cuts = st.cuts ∧ st'.pos = st.pos := by
  unfold pack1 at h
  unfold packOK proj
  split at h
  · exact absurd h (by simp)
  · rename_i s hs
    obtain rfl := Option.some.inj h
    simp [hs]
end

section
variable (E : Cols)

lemma chosen_card {sel : Finset (Fin E.n)} {chosen : List ℕ} (hnd : chosen.Nodup)
    (hch : ∀ c : ℕ, c ∈ chosen ↔ ∃ x ∈ sel, x.val = c) : chosen.length = sel.card := by
  have : chosen.toFinset = sel.map ⟨Fin.val, Fin.val_injective⟩ := by
    ext c; simp [hch c]
  rw [← List.toFinset_card_of_nodup hnd, this, Finset.card_map]

lemma rep1_sel1 (hwf : E.WF) {sel avail : Finset (Fin E.n)} {st : St1} (c : Fin E.n) (hcA : c ∈ avail)
    (hdis : Disjoint sel avail) (h : Rep1 E sel avail st) :
    Rep1 E (insert c sel) (avail.erase c) (sel1 (ofCols E) c.val st) := by
  obtain ⟨hr, hnd, hch⟩ := h
  have hcsel : c ∉ sel := fun hc => Finset.disjoint_left.mp hdis hc hcA
  refine ⟨?_, ?_, ?_⟩
  · have := flip_rep E hwf c hcsel (rep_erase E c hr)
    rw [show (⟨(sel1 (ofCols E) c.val st).avail, (sel1 (ofCols E) c.val st).synd, (sel1 (ofCols E) c.val st).seen,
      (sel1 (ofCols E) c.val st).odd, (sel1 (ofCols E) c.val st).logm, (sel1 (ofCols E) c.val st).pos,
      (sel1 (ofCols E) c.val st).nodes⟩ : Fast.St) = proj (sel1 (ofCols E) c.val st) from rfl, proj_sel1]
    exact this
  · rw [sel1_chosen]
    refine List.nodup_cons.mpr ⟨fun hc => hcsel ?_, hnd⟩
    obtain ⟨x, hx, hxc⟩ := (hch c.val).mp hc
    rwa [Fin.ext hxc] at hx
  · intro x
    rw [sel1_chosen, List.mem_cons, hch x]
    constructor
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨c, Finset.mem_insert_self c sel, rfl⟩
      · exact ⟨y, Finset.mem_insert_of_mem hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr ⟨y, hy, rfl⟩

/-- EMIT: the sorted image of the chosen columns is the finset image of sel. -/
lemma image_finset {n : ℕ} (w : SymW) (hw : permOK n w.g w.gi = true) (sel : Finset (Fin n)) (chosen : List ℕ)
    (hch : ∀ c : ℕ, c ∈ chosen ↔ ∃ x ∈ sel, x.val = c) :
    finsetOf n (imageSorted w.g chosen) = sel.map (permOf n w).toEmbedding := by
  ext x
  simp only [finsetOf, imageSorted, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_mergeSort, List.mem_map,
    Finset.mem_map_equiv, permOf, dif_pos hw]
  constructor
  · rintro ⟨c, hc, hgc⟩
    obtain ⟨y, hy, rfl⟩ := (hch c).mp hc
    have : (toPerm w.g w.gi hw) y = x := Fin.ext (by rw [toPerm_val]; exact hgc)
    rw [← this]; simpa using hy
  · intro hx
    refine ⟨((toPerm w.g w.gi hw).symm x).val, (hch _).mpr ⟨_, hx, rfl⟩, ?_⟩
    have := toPerm_val hw ((toPerm w.g w.gi hw).symm x)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

lemma mem_listSet {n : ℕ} {list : List (List ℕ)} {l : List ℕ} (h : l ∈ list) : finsetOf n l ∈ listSet n list := by
  unfold listSet; rw [List.mem_toFinset]; exact List.mem_map_of_mem h
end

end CDCert.TwoLevel
