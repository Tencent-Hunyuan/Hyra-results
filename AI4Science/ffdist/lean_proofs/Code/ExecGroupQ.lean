/- Proof of Q8 (Stmt_groupQExec): TwoLevel X5 plus group preservation. -/
import Code.ExecSpec
import TwoLevel.ExecPlan

open Matrix

namespace CDCert.Code
open CDCert CDCert.Fast CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.Code.Exec

lemma memOK_parts {n : ℕ} {grp : Array ℕ} {mem : Array (List ℕ)} (h : memOK n grp mem = true) :
    (∀ c < n, grp.getD c 0 < mem.size ∧ c ∈ mem.getD (grp.getD c 0) []) ∧
    (∀ g < mem.size, (mem.getD g []).Nodup ∧ ∀ c ∈ mem.getD g [], c < n ∧ grp.getD c 0 = g) := by
  unfold memOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨_, h1⟩, h2⟩ := h
  refine ⟨fun c hc => ⟨(h1 c hc).1, by simpa using (h1 c hc).2⟩, fun g hg => ⟨(h2 g hg).1, fun c hc => ?_⟩⟩
  simpa using (h2 g hg).2 c hc

/-- A member of the table entry g of an in-range group has group g; entries out of range are empty. -/
lemma mem_grp {n : ℕ} {grp : Array ℕ} {mem : Array (List ℕ)} (h : memOK n grp mem = true) {g c : ℕ}
    (hc : c ∈ mem.getD g []) : c < n ∧ grp.getD c 0 = g := by
  by_cases hg : g < mem.size
  · exact ((memOK_parts h).2 g hg).2 c hc
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none] at hc
    exact absurd hc (by simp)

lemma perm_inj {n : ℕ} {f fi : Array ℕ} (hp : permOK n f fi = true) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : f.getD a 0 = f.getD b 0) : a = b := by
  have h1 := ((permOK_spec hp).1 a ha).2
  have h2 := ((permOK_spec hp).1 b hb).2
  rw [← h1, ← h2, h]

theorem stmt_groupQExec : Stmt_groupQExec := by
  intro E keys roots G grp mem hE h
  unfold groupQOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hg, hm⟩, hpres⟩ := h
  obtain ⟨hG, hkey, hcov, hroots⟩ := stmt_groupExec E keys roots G hE hg
  refine ⟨⟨hG, ?_⟩, hkey, hcov, hroots⟩
  obtain ⟨hin, _⟩ := memOK_parts hm
  intro g hgm c c'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hgm
  have hp : permOK E.n w.g w.gi = true := (E.symOK_parts ((groupOK_parts hg).1 w hw)).1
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
  · -- grp (g c) = grp (g c') → grp c = grp c'
    intro heq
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
  · -- grp c = grp c' → grp (g c) = grp (g c')
    intro heq
    have hc' : c'.val ∈ mem.getD (grp.getD c.val 0) [] := by rw [heq]; exact (hin c'.val c'.2).2
    exact ((hpc c).1 c'.val hc').symm

end CDCert.Code
