import V3NativeSetup
import CDCert.FastTouch
import CDCert.FastPack

namespace CDCert.V3.Native
open CDCert.Fast

lemma getD_modify {α : Type} (a : Array α) (default : α) (k j : Nat)
    (f : α → α) (hj : j < a.size) :
    (a.modify k f).getD j default =
      if k = j then f (a.getD j default) else a.getD j default := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : k = j
  · subst k
    simp [Array.getElem?_eq_getElem hj]
  · simp [h, Array.getElem?_eq_getElem hj]

lemma scatter_size {α : Type} (entries : List (Nat × α)) (table : Array (List α)) :
    (scatter entries table).size = table.size := by
  induction entries generalizing table with
  | nil => rfl
  | cons x xs ih => simpa [scatter] using ih (table.modify x.1 (x.2 :: ·))

lemma scatter_mem {α : Type} (entries : List (Nat × α)) (table : Array (List α))
    (c : Nat) (hc : c < table.size) (value : α) :
    value ∈ (scatter entries table).getD c [] ↔
      value ∈ table.getD c [] ∨ (c, value) ∈ entries := by
  induction entries generalizing table with
  | nil => simp [scatter]
  | cons x xs ih =>
      rw [scatter, ih _ (by simpa using hc), getD_modify _ _ _ _ _ hc]
      rcases x with ⟨k, v⟩
      by_cases h : k = c
      ·
        subst k
        simp only [Prod.fst, Prod.snd, ite_true, List.mem_cons, Prod.mk.injEq, true_and]
        tauto
      · simp [h, List.mem_cons, Prod.mk.injEq, Ne.symm h]

lemma incidences_mem (M : Mx) (c d i : Nat) :
    (c, (d, i)) ∈ incidences M ↔
      d < M.touch.size ∧ i < (M.touch.getD d []).length ∧
        (M.touch.getD d []).getD i 0 = c := by
  simp only [incidences, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨row, e⟩, hrow, ⟨⟨col, j⟩, hcol, hpair⟩⟩
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hcolEq, hrowEq, hindexEq⟩ := hpair
    subst col
    subst e
    subst j
    have hr := List.mem_zipIdx hrow
    have hc := List.mem_zipIdx hcol
    simp only [Nat.zero_add, Nat.sub_zero, Array.length_toList] at hr
    simp only [Nat.zero_add, Nat.sub_zero] at hc
    have heq : M.touch.getD d [] = row := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr.2.1]
      simpa using hr.2.2.symm
    refine ⟨hr.2.1, by simpa [heq] using hc.2.1, ?_⟩
    rw [heq, List.getD_eq_getElem _ _ hc.2.1]
    exact hc.2.2.symm
  · rintro ⟨hd, hi, heq⟩
    refine ⟨(M.touch.getD d [], d), ?_, (c, i), ?_, rfl⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hd]
    · rw [List.mem_zipIdx_iff_getElem?]
      rw [List.getElem?_eq_getElem hi]
      congr 1
      simpa only [List.getD_eq_getElem _ _ hi] using heq

lemma buildColBits_size (M : Mx) : (buildColBits M).size = M.n := by
  simp [buildColBits, scatter_size]

theorem buildColBits_mem (M : Mx) (c : Nat) (hc : c < M.n) (d i : Nat) :
    (d, i) ∈ (buildColBits M).getD c [] ↔
      d < M.touch.size ∧ i < (M.touch.getD d []).length ∧
        (M.touch.getD d []).getD i 0 = c := by
  rw [buildColBits, scatter_mem _ _ _ (by simpa using hc)]
  simpa [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hc]
    using incidences_mem M c d i

lemma touch_get (M : Mx) (d : Nat) :
    ((mkPre M).touch.getD d #[]).toList = M.touch.getD d [] := by
  simp only [mkPre, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases h : M.touch[d]? <;> simp [h]

def bitEntries (m : Nat) (entries : List (Nat × Nat)) : List (Nat × Nat) :=
  entries.flatMap fun source =>
    entries.map fun target => (source.1 * m + target.1, source.2)

def orScatter (entries : List (Nat × Nat)) (table : Array Nat) : Array Nat :=
  entries.foldl (fun acc entry => acc.modify entry.1 (fun v => v ||| (1 <<< entry.2))) table

lemma orScatter_size (entries : List (Nat × Nat)) (table : Array Nat) :
    (orScatter entries table).size = table.size := by
  induction entries generalizing table with
  | nil => rfl
  | cons x xs ih =>
      change (orScatter xs (table.modify x.1 (fun v => v ||| (1 <<< x.2)))).size = _
      rw [ih, Array.size_modify]

lemma orScatter_bit (entries : List (Nat × Nat)) (table : Array Nat)
    (q : Nat) (hq : q < table.size) (i : Nat) :
    ((orScatter entries table).getD q 0).testBit i = true ↔
      (table.getD q 0).testBit i = true ∨ (q, i) ∈ entries := by
  induction entries generalizing table with
  | nil => simp [orScatter]
  | cons x xs ih =>
      change ((orScatter xs (table.modify x.1 (fun v => v ||| (1 <<< x.2)))).getD q 0).testBit i = true ↔ _
      rw [ih _ (by simpa using hq), getD_modify _ _ _ _ _ hq]
      rcases x with ⟨k, j⟩
      by_cases h : k = q
      · subst k
        simp only [Prod.fst, Prod.snd, ite_true, Nat.testBit_or, Nat.shiftLeft_eq,
          one_mul, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
          List.mem_cons, Prod.mk.injEq, true_and]
        tauto
      · simp [h, List.mem_cons, Prod.mk.injEq, Ne.symm h]

lemma addColumnMasks_eq (m : Nat) (entries : List (Nat × Nat)) (table : Array Nat) :
    addColumnMasks m entries table = orScatter (bitEntries m entries) table := by
  simp [addColumnMasks, orScatter, bitEntries, List.foldl_flatMap, List.foldl_map,
    addMaskBit]

lemma buildMasks_eq (m : Nat) (cols : Array (List (Nat × Nat))) :
    buildMasks m cols =
      orScatter (cols.toList.flatMap (bitEntries m)) (Array.replicate (m * m) 0) := by
  simp only [buildMasks, orScatter, List.foldl_flatMap]
  rw [← Array.foldl_toList]
  congr 1
  funext table entries
  exact addColumnMasks_eq m entries table

lemma buildMasks_size (m : Nat) (cols : Array (List (Nat × Nat))) :
    (buildMasks m cols).size = m * m := by
  rw [buildMasks_eq, orScatter_size, Array.size_replicate]

lemma array_mem_iff_getD {α : Type} (a : Array α) (default value : α) :
    value ∈ a.toList ↔ ∃ i, i < a.size ∧ a.getD i default = value := by
  rw [List.mem_iff_getElem]
  simp only [Array.length_toList, Array.getElem_toList]
  constructor
  · rintro ⟨i, hi, hval⟩
    exact ⟨i, hi, by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using hval⟩
  · rintro ⟨i, hi, hval⟩
    exact ⟨i, hi, by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using hval⟩

lemma flat_index_inj {m e d e' d' : Nat} (hd : d < m) (hd' : d' < m)
    (h : e * m + d = e' * m + d') : e = e' ∧ d = d' := by
  have hm : 0 < m := by omega
  have hr := congrArg (fun x => x % m) h
  have hq := congrArg (fun x => x / m) h
  have hdd : d = d' := by simpa [Nat.add_mod, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] using hr
  have hee : e = e' := by
    simpa [Nat.add_div, Nat.div_eq_of_lt hd, Nat.div_eq_of_lt hd',
      Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd', Nat.not_le_of_lt hd,
      Nat.not_le_of_lt hd', hm] using hq
  exact ⟨hee, hdd⟩

lemma buildMasks_bit (m : Nat) (cols : Array (List (Nat × Nat)))
    (hrows : ∀ entries ∈ cols.toList, ∀ p ∈ entries, p.1 < m)
    (e d : Nat) (he : e < m) (hd : d < m) (i : Nat) :
    ((buildMasks m cols).getD (e * m + d) 0).testBit i = true ↔
      ∃ c, c < cols.size ∧ (e, i) ∈ cols.getD c [] ∧
        ∃ j, (d, j) ∈ cols.getD c [] := by
  have hindex : e * m + d < m * m := by nlinarith
  rw [buildMasks_eq, orScatter_bit _ _ _ (by simpa using hindex)]
  have hzero : (Array.replicate (m * m) 0).getD (e * m + d) 0 = 0 := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hindex]
  rw [hzero]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or,
    List.mem_flatMap, bitEntries, List.mem_map]
  constructor
  · rintro ⟨entries, hc, ⟨⟨a, k⟩, ha, ⟨⟨b, j⟩, hb, hpair⟩⟩⟩
    have hbnd := hrows entries hc (b, j) hb
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hae, hbd⟩ := flat_index_inj hbnd hd hpair.1
    simp only [Prod.fst, Prod.snd] at hae hbd
    subst a
    subst b
    have hki := hpair.2
    subst k
    obtain ⟨c, hcs, heq⟩ := (array_mem_iff_getD cols [] entries).mp hc
    exact ⟨c, hcs, heq.symm ▸ ha, j, heq.symm ▸ hb⟩
  · rintro ⟨c, hc, ha, j, hb⟩
    refine ⟨cols.getD c [], (array_mem_iff_getD cols [] _).mpr ⟨c, hc, rfl⟩,
      (e, i), ha, (d, j), hb, rfl⟩

theorem mkPre_mask_bit (M : Mx) (hsize : M.touch.size = M.m)
    (hcols : ∀ e < M.m, ∀ c ∈ M.touch.getD e [], c < M.n)
    (e d : Nat) (he : e < M.m) (hd : d < M.m) (i : Nat) :
    (maskAt (mkPre M) e d).testBit i = true ↔
      i < (M.touch.getD e []).length ∧
        (M.touch.getD e []).getD i 0 ∈ M.touch.getD d [] := by
  have hrows : ∀ entries ∈ (buildColBits M).toList, ∀ p ∈ entries, p.1 < M.m := by
    intro entries hentries p hp
    obtain ⟨c, hc, heq⟩ := (array_mem_iff_getD (buildColBits M) [] entries).mp hentries
    rw [buildColBits_size] at hc
    rw [← heq] at hp
    exact hsize ▸ ((buildColBits_mem M c hc p.1 p.2).mp hp).1
  change ((buildMasks M.m (buildColBits M)).getD (e * M.m + d) 0).testBit i = true ↔ _
  rw [buildMasks_bit M.m (buildColBits M) hrows e d he hd i]
  simp only [buildColBits_size]
  constructor
  · rintro ⟨c, hc, ha, j, hb⟩
    obtain ⟨_, hi, hci⟩ := (buildColBits_mem M c hc e i).mp ha
    obtain ⟨_, hj, hcj⟩ := (buildColBits_mem M c hc d j).mp hb
    refine ⟨hi, ?_⟩
    rw [hci, ← hcj, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  · rintro ⟨hi, hmem⟩
    have hc := hcols d hd _ hmem
    obtain ⟨j, hj, hval⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨(M.touch.getD e []).getD i 0, hc,
      (buildColBits_mem M _ hc e i).mpr ⟨by omega, hi, rfl⟩,
      j, (buildColBits_mem M _ hc d j).mpr ⟨by omega, hj, ?_⟩⟩
    simpa only [List.getD_eq_getElem _ _ hj] using hval

lemma touch_getD (M : Mx) (d i : Nat) :
    ((mkPre M).touch.getD d #[]).getD i 0 = (M.touch.getD d []).getD i 0 := by
  rw [← touch_get M d]
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

lemma touch_length (M : Mx) (d : Nat) :
    ((mkPre M).touch.getD d #[]).size = (M.touch.getD d []).length := by
  rw [← touch_get M d, Array.length_toList]

lemma foldMax_bound (rows : List (List Nat)) (bound : Nat) :
    bound ≤ rows.foldl (fun b row => max b row.length) bound ∧
      ∀ row ∈ rows, row.length ≤ rows.foldl (fun b row => max b row.length) bound := by
  induction rows generalizing bound with
  | nil => simp
  | cons row rows ih =>
      obtain ⟨hb, hr⟩ := ih (max bound row.length)
      simp only [List.foldl_cons]
      refine ⟨(Nat.le_max_left _ _).trans hb, ?_⟩
      intro r h
      rcases List.mem_cons.mp h with rfl | h
      · exact (Nat.le_max_right _ _).trans hb
      · exact hr r h

theorem mkPre_maxTouch_bound (M : Mx) (d : Nat) (hd : d < M.touch.size) :
    ((mkPre M).touch.getD d #[]).size ≤ (mkPre M).maxTouch := by
  rw [touch_length]
  change (M.touch.getD d []).length ≤ M.touch.foldl (fun b row => max b row.length) 0
  rw [← Array.foldl_toList]
  exact (foldMax_bound M.touch.toList 0).2 _
    ((array_mem_iff_getD M.touch [] _).mpr ⟨d, hd, rfl⟩)

/-- All indices, array dimensions and mask bits agree with the given frozen
 incidence lists. This proposition is used only by proofs. -/
structure Pre.WF (M : Mx) (P : Pre) : Prop where
  m_eq : P.m = M.m
  touch_size : P.touch.size = M.m
  touch_get : ∀ d, (P.touch.getD d #[]).toList = M.touch.getD d []
  touch_bound : ∀ d < M.m, ∀ c ∈ (P.touch.getD d #[]).toList, c < M.n
  mask_size : P.mask.size = M.m * M.m
  colBits_size : P.colBits.size = M.n
  colBits_spec : ∀ c < M.n, ∀ d i,
    (d, i) ∈ P.colBits.getD c [] ↔ d < M.m ∧
      i < (P.touch.getD d #[]).size ∧ (P.touch.getD d #[]).getD i 0 = c
  mask_spec : ∀ e < M.m, ∀ d < M.m, ∀ i,
    (maskAt P e d).testBit i = true ↔ i < (P.touch.getD e #[]).size ∧
      (P.touch.getD e #[]).getD i 0 ∈ M.touch.getD d []
  maxTouch_bound : ∀ d < M.m, (P.touch.getD d #[]).size ≤ P.maxTouch

theorem mkPre_wf (M : Mx) (hsize : M.touch.size = M.m)
    (hcols : ∀ d < M.m, ∀ c ∈ M.touch.getD d [], c < M.n) :
    Pre.WF M (mkPre M) := by
  refine ⟨rfl, ?_, touch_get M, ?_, ?_, buildColBits_size M, ?_, ?_, ?_⟩
  · simp [mkPre, hsize]
  · intro d hd c hc
    rw [touch_get] at hc
    exact hcols d hd c hc
  · exact buildMasks_size M.m (buildColBits M)
  · intro c hc d i
    change (d, i) ∈ (buildColBits M).getD c [] ↔ _
    rw [buildColBits_mem M c hc d i, hsize, touch_length, touch_getD]
  · intro e he d hd i
    rw [mkPre_mask_bit M hsize hcols e d he hd i, touch_length, touch_getD]
  · intro d hd
    exact mkPre_maxTouch_bound M d (by omega)

/-- The public constructor receives well-formed columns; its preprocessing
 correctness has no additional caller-supplied table premise. -/
theorem mkPre_ofCols_wf (E : Cols) (hwf : E.WF) :
    Pre.WF (ofCols E) (mkPre (ofCols E)) :=
  mkPre_wf (ofCols E) (Fast.touch_size E hwf)
    (fun d _ c hc => Fast.touch_lt E hwf d c hc)

#print axioms mkPre_ofCols_wf
#print axioms mkPre_mask_bit
#print axioms buildColBits_mem

end CDCert.V3.Native
