import V3NativePack
import V3NativeSetupProof
import V3NativeStateProof
import V3RowPack
import TwoLevel.L1Sound

open Matrix
namespace CDCert.V3.Native
open CDCert Fast TwoLevel

 theorem pairBytes_spec (P : Pre) (loc : Array Nat) (data : ByteArray)
    (width base d count : Nat) (h : pairBytes P loc data width base d count = true) :
    ∀ j < count, d ≠ idAt data width base j ∧
      maskAt P d (idAt data width base j) &&& loc.getD d 0 = 0 := by
  induction count with
  | zero => intro j hj; omega
  | succ count ih =>
    simp only [pairBytes, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    intro j hj
    by_cases he : j = count
    · simpa [he] using h.1
    · exact ih h.2 j (by omega)

 theorem packBytes_spec (P : Pre) (s : State) (data : ByteArray)
    (width base count : Nat) (h : packBytes P s data width base count = true) :
    (∀ j < count, idAt data width base j < P.m ∧
      s.synd.get! (idAt data width base j) = 1) ∧
    (∀ i < count, ∀ j < i, idAt data width base i ≠ idAt data width base j ∧
      maskAt P (idAt data width base i) (idAt data width base j) &&&
        s.loc.getD (idAt data width base i) 0 = 0) := by
  induction count with
  | zero => constructor <;> intros <;> omega
  | succ count ih =>
    simp only [packBytes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hd, hs⟩, hp⟩, hr⟩ := h
    obtain ⟨ha, hb⟩ := ih hr
    constructor
    · intro j hj
      by_cases he : j = count
      · simpa [he] using And.intro hd hs
      · exact ha j (by omega)
    · intro i hi j hj
      by_cases he : i = count
      · subst i
        exact pairBytes_spec P s.loc data width base _ count hp j hj
      · exact hb i (by omega) j hj

 theorem idsInRange_spec (m : Nat) (data : ByteArray) (width base count : Nat)
    (h : idsInRange m data width base count = true) :
    ∀ i < count, idAt data width base i < m := by
  induction count with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [idsInRange, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    by_cases he : i = n
    · simpa [he] using h.1
    · exact ih h.2 i (by omega)

 theorem touch_mem_H (E : Cols) (hwf : E.WF) (d : Fin E.m) (c : Fin E.n) :
    c.val ∈ (ofCols E).touch.getD d.val [] ↔ E.toMat.H d c = 1 := by
  rw [stmt_touch E hwf d.val d.isLt]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  change (∃ a : Fin E.n, d.val ∈ E.supp.getD a.val [] ∧ a.val = c.val) ↔
    (if d.val ∈ E.supp.getD c.val [] then (1 : ZMod 2) else 0) = 1
  constructor
  · rintro ⟨a, ha, he⟩
    have : a = c := Fin.ext he
    subst a
    rw [if_pos ha]
  · intro h
    refine ⟨c, ?_, rfl⟩
    split at h
    · assumption
    · contradiction

 theorem mask_zero_disjoint (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) {sel avail : Finset (Fin E.n)} (s : State)
    (hr : Inv E P sel avail s) (d e : Fin E.m)
    (hz : maskAt P d.val e.val &&& s.loc.getD d.val 0 = 0) :
    ∀ c ∈ avail, E.toMat.H d c = 1 → E.toMat.H e c ≠ 1 := by
  intro c hc hdc hec
  have hcd := (touch_mem_H E hwf d c).mpr hdc
  have hce := (touch_mem_H E hwf e c).mpr hec
  rw [← hp.touch_get d.val] at hcd
  obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.mp hcd
  have his : i < (P.touch.getD d.val #[]).size := by simpa using hi
  have heq : (P.touch.getD d.val #[]).getD i 0 = c.val := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem his]
    exact hic
  have hm : (maskAt P d.val e.val).testBit i = true :=
    (hp.mask_spec d.val d.isLt e.val e.isLt i).mpr ⟨his, heq.symm ▸ hce⟩
  have hd : d.val < P.touch.size := by rw [hp.touch_size]; exact d.isLt
  have hl := hr.2.2 d.val hd i
  have ha : s.avail.get! c.val = 1 := by
    have hh := hr.1.1.2.2.2.1 c
    simpa only [toExec, if_pos hc] using hh
  have hl' : (s.loc.getD d.val 0).testBit i = true := by
    rw [hl, heq, ha]
    simp only [his, decide_true, Bool.true_and, beq_self_eq_true]
  have hh := congrArg (fun x : Nat => x.testBit i) hz
  simp only [Nat.testBit_and, hm, hl', Bool.and_self, Nat.zero_testBit, Bool.true_eq_false] at hh

 theorem loc_zero_empty (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) {sel avail : Finset (Fin E.n)} (s : State)
    (hr : Inv E P sel avail s) (d : Nat) (hd : d < E.m)
    (hz : s.loc.getD d 0 = 0) : E.toMat.nbrs avail d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  change Fin E.n at c
  obtain ⟨hd', hca, hH⟩ := E.toMat.mem_nbrs.mp hc
  have hcd := (touch_mem_H E hwf ⟨d, hd⟩ c).mpr hH
  rw [← hp.touch_get d] at hcd
  obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.mp hcd
  have his : i < (P.touch.getD d #[]).size := by simpa using hi
  have heq : (P.touch.getD d #[]).getD i 0 = c.val := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem his]
    exact hic
  have hl := hr.2.2 d (by rw [hp.touch_size]; exact hd) i
  have ha : s.avail.get! c.val = 1 := by
    have hh := hr.1.1.2.2.2.1 c
    change s.avail.get! c.val = (if c ∈ avail then 1 else 0) at hh
    exact hh.trans (if_pos hca)
  rw [hz, heq, ha] at hl
  simp only [his, decide_true, Bool.true_and, beq_self_eq_true, Nat.zero_testBit, Bool.false_eq_true] at hl

 theorem packBytes_decoded (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) {sel avail : Finset (Fin E.n)} (s : State)
    (hr : Inv E P sel avail s) (data : ByteArray) (width base count : Nat)
    (h : packBytes P s data width base count = true) :
    (readIds data width base count).Nodup ∧
    (∀ d ∈ readIds data width base count, E.toMat.odd sel d) ∧
    (readIds data width base count).Pairwise
      (fun d e => ∀ c, c ∈ E.toMat.nbrs avail d → c ∉ E.toMat.nbrs avail e) := by
  obtain ⟨hrange, hpairs⟩ := packBytes_spec P s data width base count h
  have hsize : (readIds data width base count).length = count := by simp [readIds]
  have hget : ∀ i (hi : i < (readIds data width base count).length),
      (readIds data width base count)[i] = idAt data width base i := by
    intro i hi
    simp only [readIds, List.getElem_map, List.getElem_range]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hget i hi, hget j hj]
    exact Ne.symm (hpairs j (hsize ▸ hj) i hij).1
  · intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    rw [hget i hi]
    have ht := hrange i (hsize ▸ hi)
    apply (Fast.odd_iff_fast E hr.1.1 _).mp
    simp only [hp.m_eq] at ht
    simp only [Bool.and_eq_true]
    exact ⟨decide_eq_true ht.1, by simp only [toExec, proj, ht.2, beq_self_eq_true]⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij c hci hcj
    change Fin E.n at c
    rw [hget i hi] at hci
    rw [hget j hj] at hcj
    obtain ⟨hdi, hca, hHi⟩ := E.toMat.mem_nbrs.mp hci
    obtain ⟨hdj, _, hHj⟩ := E.toMat.mem_nbrs.mp hcj
    exact mask_zero_disjoint E hwf P hp s hr ⟨_, hdj⟩ ⟨_, hdi⟩
      (hpairs j (hsize ▸ hj) i hij).2 c hca hHj hHi

 theorem packBytes_good1 (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) (W : Nat) (G : List (Equiv.Perm (Fin E.n)))
    (out : Finset (Finset (Fin E.n))) {sel avail : Finset (Fin E.n)}
    (hdis : Disjoint sel avail) (hne : sel.Nonempty) (s : State)
    (hr : Inv E P sel avail s) (data : ByteArray) (width base count : Nat)
    (h : packBytes P s data width base count = true)
    (hlen : W - sel.card < count) : Good1 E.toMat W G out sel avail := by
  obtain ⟨hnd, hodd, hpair⟩ := packBytes_decoded E hwf P hp s hr data width base count h
  apply stmt_l1NodeSound E.toMat W G out sel avail (.pack (readIds data width base count)) hdis hne
  have hlen' : W - sel.card < (readIds data width base count).length := by
    simpa only [readIds, List.length_map, List.length_range] using hlen
  exact ⟨hlen', hnd, hodd, hpair⟩

end CDCert.V3.Native
