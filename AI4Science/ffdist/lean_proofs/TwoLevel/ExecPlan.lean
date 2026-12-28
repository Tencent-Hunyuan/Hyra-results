/- Proofs of X4 (Stmt_projExec) and X5 (Stmt_groupExec): the plan checks. -/
import TwoLevel.ExecSpec
import TwoLevel.ExecBasic
import CDCert.AllSound
import CDCert.Cover

open Matrix

namespace CDCert.TwoLevel
open CDCert CDCert.Fast Exec

/-! ### X4: projection -/

/-- The span table is the incidence table of the matrix whose "columns" are the span rows. -/
lemma spanTab_eq (Em Rm : ℕ) (span : Array (List ℕ)) : spanTab Em Rm span = incOf ⟨Rm, 0, Em, span, #[], #[]⟩ := rfl

lemma spanTab_get {Em Rm : ℕ} (span : Array (List ℕ)) {i d : ℕ} (hi : i < Em) (hd : d < Rm) :
    (spanTab Em Rm span).get! (i * Rm + d) = if d ∈ span.getD i [] then 1 else 0 := by
  rw [spanTab_eq]; exact incOf_get _ i d hi hd

lemma foldl_xor (f : ℕ → Bool) : ∀ (l : List ℕ) (b : Bool),
    l.foldl (fun acc d => acc != f d) b = (b != ((l.filter f).length % 2 == 1)) := by
  intro l
  induction l with
  | nil => intro b; simp
  | cons x xs ih =>
    intro b
    rw [List.foldl_cons, ih, List.filter_cons]
    by_cases hx : f x = true
    · rw [if_pos hx, hx, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one (xs.filter f).length with h | h <;>
        cases b <;> simp [h, Nat.succ_mod_two_eq_one_iff]
    · rw [if_neg hx]; simp only [Bool.not_eq_true] at hx; simp [hx]

lemma ite_of_beq {P : Prop} [Decidable P] {n : ℕ} (h : (decide P == (n % 2 == 1)) = true) :
    (if P then (1 : ZMod 2) else 0) = (n : ZMod 2) := by
  rw [natCast_zmod2]
  by_cases hP : P <;> by_cases hn : n % 2 = 1 <;> simp_all

lemma projOK_parts {R E : Cols} {cmap : Array ℕ} {span : Array (List ℕ)} (h : projOK R E cmap span = true) :
    R.WF ∧ E.WF ∧ R.k = E.k ∧ rowsOK E.m R.m span = true ∧
    ∀ c < R.n, ((if cmap.getD c E.n < E.n then (List.range R.k).all (fun j =>
        (R.lab.getD c []).contains j == (E.lab.getD (cmap.getD c E.n) []).contains j)
       else (R.lab.getD c []).isEmpty) = true) ∧
      ∀ i < E.m, ((decide (cmap.getD c E.n < E.n) && (E.supp.getD (cmap.getD c E.n) []).contains i) ==
        ((R.supp.getD c []).foldl (fun acc d => acc != ((spanTab E.m R.m span).get! (i * R.m + d) == 1)) false))
          = true := by
  unfold projOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hR, hE⟩, hk⟩, _⟩, hrows⟩, hall⟩ := h
  refine ⟨of_decide_eq_true hR, of_decide_eq_true hE, (beq_iff_eq.mp hk), hrows, fun c hc => ?_⟩
  have := List.all_eq_true.mp hall c (List.mem_range.mpr hc)
  rw [Bool.and_eq_true] at this
  exact ⟨this.1, fun i hi => List.all_eq_true.mp this.2 i (List.mem_range.mpr hi)⟩

lemma classOf_pos {R E : Cols} {cmap : Array ℕ} (c : Fin R.toMat.n) (hk : cmap.getD c.val E.n < E.n) :
    (classOf R E cmap).cls c = some ⟨_, hk⟩ := dif_pos hk

lemma classOf_neg {R E : Cols} {cmap : Array ℕ} (c : Fin R.toMat.n) (hk : ¬ cmap.getD c.val E.n < E.n) :
    (classOf R E cmap).cls c = none := dif_neg hk

theorem stmt_projExec : Stmt_projExec := by
  intro R E cmap span h
  obtain ⟨hR, _, hk, hrows, hcol⟩ := projOK_parts h
  refine ⟨hk.symm, ⟨fun i d => if d.val ∈ span.getD i.val [] then 1 else 0, fun c => ?_⟩, fun c j => ?_⟩
  · funext i
    obtain ⟨_, hspan⟩ := hcol c.val c.2
    have hi := hspan i.val i.2
    obtain ⟨hnd, hlt⟩ := hR.2.2.1 c.val c.2
    -- the executable parity is the parity of span[i] ∩ supp(c)
    have hfl : (R.supp.getD c.val []).filter (fun d => (spanTab E.m R.m span).get! (i.val * R.m + d) == 1) =
        (R.supp.getD c.val []).filter (fun d => decide (d ∈ span.getD i.val [])) := by
      apply List.filter_congr
      intro d hd
      rw [spanTab_get (Em := E.m) span i.2 (hlt d hd)]
      by_cases hm : d ∈ span.getD i.val []
      · rw [if_pos hm, decide_eq_true hm]; rfl
      · rw [if_neg hm, decide_eq_false hm]; rfl
    rw [foldl_xor, hfl] at hi
    simp only [Bool.false_bne] at hi
    have hrhs : ((fun (i : Fin E.toMat.m) (d : Fin R.toMat.m) => if d.val ∈ span.getD i.val [] then (1 : ZMod 2) else 0)
        *ᵥ fun d => R.toMat.H d c) i =
        (((R.supp.getD c.val []).filter (fun d => decide (d ∈ span.getD i.val []))).length : ZMod 2) := by
      rw [← sum_list_indicator _ hnd hlt]
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro d _
      rw [mul_comm]; rfl
    rw [hrhs]
    unfold ClassMap.s
    by_cases hk' : cmap.getD c.val E.n < E.n
    · rw [classOf_pos c hk']
      show (if i.val ∈ E.supp.getD (cmap.getD c.val E.n) [] then (1 : ZMod 2) else 0) = _
      apply ite_of_beq
      have hk'' : cmap[c.val]?.getD E.n < E.n := by simpa [Array.getD_eq_getD_getElem?] using hk'
      simpa [hk''] using hi
    · rw [classOf_neg c hk']
      show (0 : ZMod 2) = _
      have hk'' : ¬ cmap[c.val]?.getD E.n < E.n := by simpa [Array.getD_eq_getD_getElem?] using hk'
      rw [← ite_of_beq (P := False) (by simpa [hk''] using hi)]; rfl
  · obtain ⟨hlab, _⟩ := hcol c.val c.2
    unfold ClassMap.o
    show _ = (if (Fin.cast hk.symm j).val ∈ R.lab.getD c.val [] then 1 else 0)
    simp only [Fin.coe_cast]
    split_ifs at hlab with hk'
    · rw [classOf_pos c hk']
      show (if j.val ∈ E.lab.getD (cmap.getD c.val E.n) [] then (1 : ZMod 2) else 0) = _
      have hj : j.val < R.k := hk ▸ j.2
      have := List.all_eq_true.mp hlab j.val (List.mem_range.mpr hj)
      rw [beq_iff_eq] at this
      have hiff : j.val ∈ R.lab.getD c.val [] ↔ j.val ∈ E.lab.getD (cmap.getD c.val E.n) [] := by
        rw [← List.contains_iff_mem, ← List.contains_iff_mem, this]
      by_cases hm : j.val ∈ R.lab.getD c.val []
      · rw [if_pos hm, if_pos (hiff.mp hm)]
      · rw [if_neg hm, if_neg (fun h' => hm (hiff.mpr h'))]
    · rw [classOf_neg c hk']
      show (0 : ZMod 2) = _
      rw [List.isEmpty_iff] at hlab
      rw [hlab]; simp

/-! ### X5: the E' group -/

lemma permOf_eq {n : ℕ} {w : SymW} (h : permOK n w.g w.gi = true) : permOf n w = toPerm w.g w.gi h := by
  unfold permOf; rw [dif_pos h]

lemma groupOK_parts {E : Cols} {keys roots : Array ℕ} {G : List SymW} (h : groupOK E keys roots G = true) :
    (∀ w ∈ G, symOK E false keys w = true) ∧ (∃ w ∈ G, ∀ c < E.n, w.g.getD c 0 = c) ∧
    (∀ a ∈ G, ∀ b ∈ G, ∃ w ∈ G,
      w.g.extract 0 E.n = ((List.range E.n).map (fun c => a.g.getD (b.g.getD c 0) 0)).toArray) ∧
    (∀ r ∈ roots.toList, r < E.n) ∧ (∀ c < E.n, ∃ w ∈ G, w.g.getD c 0 ∈ roots.toList) := by
  unfold groupOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hsym, hid⟩, hcomp⟩, hroots⟩, hcov⟩ := h
  refine ⟨fun w hw => List.all_eq_true.mp hsym w hw, ?_, fun a ha b hb => ?_, fun r hr => ?_, fun c hc => ?_⟩
  · obtain ⟨w, hw, h1⟩ := List.any_eq_true.mp hid
    exact ⟨w, hw, fun c hc => beq_iff_eq.mp (List.all_eq_true.mp h1 c (List.mem_range.mpr hc))⟩
  · have := List.all_eq_true.mp (List.all_eq_true.mp hcomp a ha) b hb
    obtain ⟨w, hw, h1⟩ := List.any_eq_true.mp this
    exact ⟨w, hw, beq_iff_eq.mp h1⟩
  · rw [Array.all_eq_true] at hroots
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hr)
    exact of_decide_eq_true (hroots i hi)
  · obtain ⟨w, hw, h1⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov c (List.mem_range.mpr hc))
    exact ⟨w, hw, Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h1)⟩

lemma extract_getD {a : Array ℕ} {n c : ℕ} {b : Array ℕ} (h : a.extract 0 n = b) (hb : b.size = n) (hc : c < n) :
    a.getD c 0 = b.getD c 0 := by
  have hsz : min n a.size - 0 = n := by rw [← Array.size_extract, h, hb]
  have hca : c < a.size := by omega
  rw [← h]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  rw [if_pos (by omega), Nat.zero_add]

theorem stmt_groupExec : Stmt_groupExec := by
  intro E keys roots G _ h
  obtain ⟨hsym, ⟨wid, hwid, hid⟩, hcomp, hroots, hcov⟩ := groupOK_parts h
  have hp : ∀ w ∈ G, permOK E.n w.g w.gi = true := fun w hw => (E.symOK_parts (hsym w hw)).1
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, hroots⟩
  · refine List.mem_map.mpr ⟨wid, hwid, ?_⟩
    ext c
    rw [permOf_eq (hp wid hwid), toPerm_val]
    exact hid c.val c.2
  · intro g hg g' hg'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨w, hw, hext⟩ := hcomp a ha b hb
    refine List.mem_map.mpr ⟨w, hw, ?_⟩
    ext c
    show (permOf E.n w c).val = (permOf E.n a (permOf E.n b c)).val
    rw [permOf_eq (hp w hw), permOf_eq (hp a ha), permOf_eq (hp b hb), toPerm_val, toPerm_val, toPerm_val]
    rw [extract_getD hext (by simp) c.2]
    simp [Array.getD_eq_getD_getElem?, c.2]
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
    obtain ⟨w, hw, hr⟩ := hcov c.val c.2
    refine ⟨permOf E.n w, List.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [permOf_eq (hp w hw), toPerm_val]
    exact hr

end CDCert.TwoLevel
