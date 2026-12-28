/- Proofs of X5g (Stmt_genExec) and Q8g (Stmt_genQExec). . -/
import Group.GenSpec
import TwoLevel.ExecPlan
import Code.ExecGroupQ

open Matrix

namespace CDCert.Group
open CDCert CDCert.Fast CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.Code CDCert.Code.Exec

lemma bset_noop (t : ByteArray) (r : ℕ) (v : UInt8) (hr : t.size ≤ r) : t.set! r v = t := by
  obtain ⟨d⟩ := t; simp only [ByteArray.size] at hr
  simp [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.setIfInBounds, hr]

lemma bget_set1 (t : ByteArray) (r x : ℕ) (h : (t.set! r 1).get! x = 1) : x = r ∨ t.get! x = 1 := by
  by_cases hr : r < t.size
  · rw [bget_set _ _ _ _ hr] at h
    by_cases hrx : r = x
    · exact Or.inl hrx.symm
    · rw [if_neg hrx] at h; exact Or.inr h
  · rw [bset_noop t r 1 (by omega)] at h; exact Or.inr h

lemma rootTab_mem (n : ℕ) (roots : Array ℕ) (x : ℕ) (h : (rootTab n roots).get! x = 1) : x ∈ roots.toList := by
  unfold rootTab at h
  rw [← Array.foldl_toList] at h
  have key : ∀ (l : List ℕ) (t : ByteArray), (l.foldl (fun t r => t.set! r 1) t).get! x = 1 → x ∈ l ∨ t.get! x = 1 := by
    intro l
    induction l with
    | nil => intro t h; exact Or.inr h
    | cons r l ih =>
      intro t h
      rcases ih _ h with h1 | h1
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · rcases bget_set1 t r x h1 with h2 | h2
        · exact Or.inl (h2 ▸ List.mem_cons_self ..)
        · exact Or.inr h2
  rcases key _ _ h with h1 | h1
  · exact h1
  · exfalso
    rw [bget_eq] at h1
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h1
    split at h1 <;> simp at h1

lemma genOK_parts {E : Cols} {keys roots : Array ℕ} {gens : List SymW} {words : Array (List ℕ)}
    (h : genOK E keys roots gens words = true) :
    (∀ w ∈ gens, symOK E false keys w = true) ∧ (∀ r ∈ roots.toList, r < E.n) ∧ words.size = E.n ∧
    ∀ c < E.n, (∀ i ∈ words.getD c [], i < gens.length) ∧
      (rootTab E.n roots).get! (applyWord gens.toArray (words.getD c []) c) = 1 := by
  unfold genOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range, Array.all_eq_true'] at h
  obtain ⟨⟨⟨hs, hr⟩, hw⟩, hc⟩ := h
  refine ⟨hs, fun r hrm => ?_, hw, fun c hcn => ⟨fun i hi => (hc c hcn).1 i hi, (hc c hcn).2⟩⟩
  have := hr r (Array.mem_toList_iff.mp hrm)
  simpa using this

/-- The word, as permutations, in product order (the first letter acts first, so it is last in the product). -/
def wordPerms (n : ℕ) (gens : List SymW) (w : List ℕ) : List (Equiv.Perm (Fin n)) :=
  (w.map (fun i => permOf n (gens.getD i symW0))).reverse

lemma applyWord_eq {n : ℕ} {gens : List SymW} (hp : ∀ g ∈ gens, permOK n g.g g.gi = true) :
    ∀ (w : List ℕ) (c : Fin n), (∀ i ∈ w, i < gens.length) →
      applyWord gens.toArray w c.val = ((wordPerms n gens w).prod c).val := by
  intro w
  induction w with
  | nil => intro c _; simp [applyWord, wordPerms]
  | cons i w ih =>
    intro c hi
    have hil : i < gens.length := hi i (List.mem_cons_self ..)
    have hmem : gens.getD i symW0 ∈ gens := by
      rw [List.getD_eq_getElem _ _ hil]; exact List.getElem_mem hil
    have hpi := hp _ hmem
    have harr : gens.toArray.getD i symW0 = gens.getD i symW0 := by
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    have hstep : (gens.toArray.getD i symW0).g.getD c.val 0 = (permOf n (gens.getD i symW0) c).val := by
      rw [harr, permOf_eq hpi, toPerm_val]
    simp only [applyWord]
    rw [hstep, ih _ (fun j hj => hi j (List.mem_cons_of_mem _ hj))]
    simp [wordPerms, List.prod_append, Equiv.Perm.mul_apply]

lemma wordPerms_mem {n : ℕ} {gens : List SymW} (w : List ℕ) (hw : ∀ i ∈ w, i < gens.length) :
    ∀ x ∈ wordPerms n gens w, x ∈ permsOf n gens := by
  intro x hx
  simp only [wordPerms, List.mem_reverse, List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hil := hw i hi
  refine List.mem_map.mpr ⟨gens.getD i symW0, ?_, rfl⟩
  rw [List.getD_eq_getElem _ _ hil]; exact List.getElem_mem hil

theorem stmt_genExec : Stmt_genExec := by
  intro E keys roots gens words _ h
  obtain ⟨hsym, hroots, _, hcov⟩ := genOK_parts h
  have hp : ∀ w ∈ gens, permOK E.n w.g w.gi = true := fun w hw => (E.symOK_parts (hsym w hw)).1
  refine ⟨?_, ?_, ?_, hroots⟩
  · intro g hg
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    rw [permOf_eq (hp w hw)]
    exact ⟨⟨toPerm w.p w.pinv (E.symOK_parts (hsym w hw)).2.1, E.symOK_H (hsym w hw)⟩,
      stmt_symWitness E.toMat _ (toPerm w.p w.pinv (E.symOK_parts (hsym w hw)).2.1) (E.Amat w) (E.Nmat w)
        (E.symOK_H (hsym w hw)) (E.symOK_L (hsym w hw))⟩
  · intro g hg c
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
    rw [permOf_eq (hp w hw)]
    exact E.symOK_key (hsym w hw) c
  · intro c
    obtain ⟨hi, hr⟩ := hcov c.val c.2
    refine ⟨wordPerms E.n gens (words.getD c.val []), wordPerms_mem _ hi, ?_⟩
    rw [← applyWord_eq hp _ c hi]
    exact rootTab_mem E.n roots _ hr

theorem stmt_genQExec : Stmt_genQExec := by
  intro E keys roots gens words grp mem hE h
  unfold genQOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hg, hm⟩, hpres⟩ := h
  obtain ⟨hsy, hkey, hcov, hroots⟩ := stmt_genExec E keys roots gens words hE hg
  refine ⟨fun g hgm => ⟨(hsy g hgm).1, (hsy g hgm).2, ?_⟩, hkey, hcov, hroots⟩
  obtain ⟨hin, _⟩ := memOK_parts hm
  intro c c'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hgm
  have hp : permOK E.n w.g w.gi = true := (E.symOK_parts ((genOK_parts hg).1 w hw)).1
  have hval : ∀ x : Fin E.n, ((permOf E.n w) x).val = w.g.getD x.val 0 := by
    intro x; simp [permOf, dif_pos hp]
  have hw' := List.all_eq_true.mp (List.all_eq_true.mp hpres w hw)
  have hpc : ∀ x : Fin E.n, (∀ c' ∈ mem.getD (grp.getD x.val 0) [], grp.getD (w.g.getD c' 0) 0 = grp.getD (w.g.getD x.val 0) 0) ∧
      (mem.getD (grp.getD x.val 0) []).length = (mem.getD (grp.getD (w.g.getD x.val 0) 0) []).length := by
    intro x
    have := hw' x.val (List.mem_range.mpr x.2)
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
    exact this
  show grp.getD ((permOf E.n w) c).val 0 = grp.getD ((permOf E.n w) c').val 0 ↔ grp.getD c.val 0 = grp.getD c'.val 0
  rw [hval c, hval c']
  constructor
  · intro heq
    classical
    set A := (mem.getD (grp.getD c.val 0) []) with hA
    set T := (mem.getD (grp.getD (w.g.getD c.val 0) 0) []) with hT
    have hAn : ∀ a ∈ A, a < E.n := fun a ha => (mem_grp hm ha).1
    have hAnd : A.Nodup := ((memOK_parts hm).2 _ (hin c.val c.2).1).1
    have hgc : w.g.getD c.val 0 < E.n := ((permOK_spec hp).1 c.val c.2).1
    have hTnd : T.Nodup := ((memOK_parts hm).2 _ (hin _ hgc).1).1
    let f : ℕ → ℕ := fun a => w.g.getD a 0
    have hsub : A.toFinset.image f ⊆ T.toFinset := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      rw [List.mem_toFinset] at ha ⊢
      have ha' := (hpc c).1 a ha
      have hfa : f a < E.n := ((permOK_spec hp).1 a (hAn a ha)).1
      have := (hin (f a) hfa).2
      simp only [f] at this ⊢; rw [ha'] at this; exact this
    have hinj : Set.InjOn f A.toFinset := by
      intro a ha b hb hab
      exact perm_inj hp (hAn a (List.mem_toFinset.mp ha)) (hAn b (List.mem_toFinset.mp hb)) hab
    have hcard : (A.toFinset.image f).card = T.toFinset.card := by
      rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hAnd, List.toFinset_card_of_nodup hTnd]
      exact (hpc c).2
    have heqs := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hgc' : w.g.getD c'.val 0 < E.n := ((permOK_spec hp).1 c'.val c'.2).1
    have hmemT : f c'.val ∈ T.toFinset := by
      rw [List.mem_toFinset]
      show w.g.getD c'.val 0 ∈ mem.getD (grp.getD (w.g.getD c.val 0) 0) []
      rw [heq]; exact (hin _ hgc').2
    rw [← heqs] at hmemT
    obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp hmemT
    have := perm_inj hp (hAn a (List.mem_toFinset.mp ha)) c'.2 hfa
    subst this
    exact ((mem_grp hm (List.mem_toFinset.mp ha)).2).symm
  · intro heq
    have hc' : c'.val ∈ mem.getD (grp.getD c.val 0) [] := by rw [heq]; exact (hin c'.val c'.2).2
    exact ((hpc c).1 c'.val hc').symm

end CDCert.Group
