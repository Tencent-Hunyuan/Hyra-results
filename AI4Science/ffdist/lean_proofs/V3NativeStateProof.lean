import V3NativeState
import V3NativeSetupProof
import TwoLevel.ExecL1lem
import TwoLevel.ExecL1
import Mathlib.Tactic

namespace CDCert.V3.Native
open CDCert CDCert.Fast CDCert.TwoLevel

/-- The legacy record is used only as a proof projection. No scratch buffer is
 stored or maintained by the native executable. -/
def toExec (E : Cols) (s : State) : Exec.St1 :=
  ⟨s.avail, s.synd, ByteArray.mk (Array.replicate E.n 0), s.odd, s.logm,
    s.chosen, s.pos, s.nodes, []⟩

def Rep (E : Cols) (sel avail : Finset (Fin E.n)) (s : State) : Prop :=
  TwoLevel.Rep1 E sel avail (toExec E s)

/-- All bits, including padding above the row length, have their exact meaning. -/
def LocInv (P : Pre) (avail : ByteArray) (loc : Array Nat) : Prop :=
  loc.size = P.touch.size ∧ ∀ d, d < P.touch.size → ∀ i,
    (loc.getD d 0).testBit i =
      (decide (i < (P.touch.getD d #[]).size) &&
        (avail.get! ((P.touch.getD d #[]).getD i 0) == 1))

/-- The sparse-update interface needed from canonical preprocessing. -/
def ColumnBitsCorrect (P : Pre) (c : Nat) : Prop :=
  ∀ d i, (d, i) ∈ P.colBits.getD c [] ↔
    d < P.touch.size ∧ i < (P.touch.getD d #[]).size ∧
      (P.touch.getD d #[]).getD i 0 = c

theorem updateLocCached_map (value : Bool) (bits : List (Nat × Nat)) (loc : Array Nat) :
    updateLocCached value (bits.map (fun bit => (bit.1, (1 : Nat) <<< bit.2))) loc =
      updateLoc value bits loc := by
  induction bits generalizing loc with
  | nil => rfl
  | cons bit rest ih =>
    simp only [List.map_cons, updateLocCached, updateLoc, clearBit]
    exact ih _

@[simp] theorem updateLocCached_pre (P : Pre) (value : Bool) (c : Nat) (loc : Array Nat) :
    updateLocCached value (P.cachedBits.getD c []) loc =
      updateLoc value (P.colBits.getD c []) loc := by
  rw [P.cachedBits_eq]
  have hm : (P.colBits.map (List.map (fun bit => (bit.1, (1 : Nat) <<< bit.2)))).getD c [] =
      (P.colBits.getD c []).map (fun bit => (bit.1, (1 : Nat) <<< bit.2)) := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases h : P.colBits[c]? <;> simp [h]
  rw [hm, updateLocCached_map]

@[simp] theorem toExec_initState (E : Cols) (M : Mx) (P : Pre) (snap : Exec.Snap) :
    toExec E (initState M P snap) =
      ⟨snap.avail, snap.synd, ByteArray.mk (Array.replicate E.n 0),
        snap.odd, snap.logm, snap.chosen, 0, 0, []⟩ := rfl

 theorem initState_rep (E : Cols) (M : Mx) (P : Pre) (snap : Exec.Snap)
    (sel avail : Finset (Fin E.n)) (h : RepSnap E sel avail snap) :
    Rep E sel avail (initState M P snap) := h

@[simp] theorem toExec_select (E : Cols) (M : Mx) (P : Pre) (c : Nat) (s : State) :
    toExec E (select M P c s) = Exec.sel1 M c (toExec E s) := by
  cases s
  rfl

@[simp] theorem toExec_deselect (E : Cols) (M : Mx) (c : Nat) (s : State) :
    toExec E (deselect M c s) = Exec.desel1 M c (toExec E s) := by
  cases s
  rfl

 theorem select_rep (E : Cols) (hwf : E.WF) (P : Pre)
    {sel avail : Finset (Fin E.n)} (c : Fin E.n) (hc : c ∈ avail)
    (hdis : Disjoint sel avail) (s : State) (hr : Rep E sel avail s) :
    Rep E (insert c sel) (avail.erase c) (select (ofCols E) P c.val s) := by
  unfold Rep
  rw [toExec_select]
  exact rep1_sel1 E hwf c hc hdis hr

@[simp] theorem select_chosen (M : Mx) (P : Pre) (c : Nat) (s : State) :
    (select M P c s).chosen = c :: s.chosen := rfl

@[simp] theorem deselect_chosen (M : Mx) (c : Nat) (s : State) :
    (deselect M c s).chosen = s.chosen.tail := rfl

 theorem deselect_rep (E : Cols) (hwf : E.WF) {sel avail previousAvail : Finset (Fin E.n)}
    (c : Fin E.n) (hc : c ∉ sel) (s previous : State)
    (hr : Rep E (insert c sel) avail s) (hp : Rep E sel previousAvail previous)
    (hchosen : s.chosen = c.val :: previous.chosen) :
    Rep E sel avail (deselect (ofCols E) c.val s) := by
  refine ⟨?_, ?_, ?_⟩
  · change Fast.Rep E sel avail (TwoLevel.proj (toExec E (deselect (ofCols E) c.val s)))
    rw [toExec_deselect, proj_desel1]
    exact flip_unrep E hwf c hc hr.1
  · change (deselect (ofCols E) c.val s).chosen.Nodup
    simpa only [deselect_chosen, hchosen, List.tail_cons, toExec] using hp.2.1
  · intro x
    change x ∈ (deselect (ofCols E) c.val s).chosen ↔ _
    simpa only [deselect_chosen, hchosen, List.tail_cons, toExec] using hp.2.2 x

@[simp] theorem toExec_restore (E : Cols) (P : Pre) (cs : List Nat) (s : State) :
    toExec E (restore P cs s) = Exec.restore1 cs (toExec E s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [restore, ih]
    rfl

 theorem restore_rep (E : Cols) (P : Pre) (sel avail : Finset (Fin E.n))
    (cs : List (Fin E.n)) (s : State) (hr : Rep E sel avail s) :
    Rep E sel (avail ∪ cs.toFinset) (restore P (cs.map Fin.val) s) := by
  unfold Rep
  rw [toExec_restore]
  obtain ⟨hp, hc, _⟩ := proj_restore1 (cs.map Fin.val) (toExec E s)
  refine ⟨?_, ?_, ?_⟩
  · change Fast.Rep E sel (avail ∪ cs.toFinset) (TwoLevel.proj _)
    rw [hp]
    exact rep_restoreAvail E cs avail (TwoLevel.proj (toExec E s)) hr.1
  · rw [hc]
    exact hr.2.1
  · intro c
    rw [hc]
    exact hr.2.2 c

 theorem setPos_rep (E : Cols) {sel avail : Finset (Fin E.n)}
    (s : State) (p : Nat) (hr : Rep E sel avail s) : Rep E sel avail (setPos p s) := by
  exact rep1_setPos E p hr

 theorem bump_rep (E : Cols) {sel avail : Finset (Fin E.n)}
    (s : State) (hr : Rep E sel avail s) : Rep E sel avail (bump s) := by
  exact rep1_bump E hr

 theorem fail_rep (E : Cols) {sel avail : Finset (Fin E.n)}
    (s : State) (hr : Rep E sel avail s) : Rep E sel avail (fail s) := hr

 theorem localMask_testBit (a : ByteArray) (xs : List Nat) (i : Nat) :
    (localMask a xs).testBit i =
      (decide (i < xs.length) && (a.get! (xs.getD i 0) == 1)) := by
  induction xs generalizing i with
  | nil => simp [localMask]
  | cons c cs ih =>
    cases i with
    | zero =>
      cases h : (a.get! c == 1) <;>
        simp [localMask, h]
    | succ i =>
      have hone : Nat.testBit 1 (i + 1) = false := by
        simpa using (Nat.testBit_two_pow_of_ne (n := 0) (m := i + 1) (by omega))
      cases h : (a.get! c == 1) <;>
        simp [localMask, h, Nat.testBit_shiftLeft, Nat.testBit_or, ih, hone]

 theorem clearBit_testBit (x j i : Nat) :
    (clearBit x j).testBit i = if i = j then false else x.testBit i := by
  have hpow : (1 : Nat) <<< j = 2 ^ j := by simp [Nat.shiftLeft_eq]
  simp only [clearBit, Nat.testBit_xor, Nat.testBit_and, hpow, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst i
    cases x.testBit j <;> simp
  · simp [Ne.symm h, h]

theorem initLoc_inv (P : Pre) (a : ByteArray) : LocInv P a (initLoc P a) := by
  refine ⟨by simp [initLoc], ?_⟩
  intro d hd i
  have hget : (initLoc P a).getD d 0 = localMask a (P.touch.getD d #[]).toList := by
    simp [initLoc, Array.getD_eq_getD_getElem?, hd]
  rw [hget, localMask_testBit]
  simp

@[simp] theorem updateLoc_size (value : Bool) (bits : List (Nat × Nat)) (loc : Array Nat) :
    (updateLoc value bits loc).size = loc.size := by
  induction bits generalizing loc with
  | nil => rfl
  | cons bit rest ih => simp [updateLoc, ih]

private theorem getD_set (loc : Array Nat) (d e value : Nat) (hd : d < loc.size) :
    (loc.set! d value).getD e 0 = if d = e then value else loc.getD e 0 := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : d = e
  · subst e
    simp [hd]
  · simp [h]

 theorem updateLoc_testBit (value : Bool) (bits : List (Nat × Nat))
    (loc : Array Nat) (hbits : ∀ b ∈ bits, b.1 < loc.size) (d i : Nat) :
    ((updateLoc value bits loc).getD d 0).testBit i =
      if (d, i) ∈ bits then value else (loc.getD d 0).testBit i := by
  induction bits generalizing loc with
  | nil => simp [updateLoc]
  | cons b rest ih =>
    rcases b with ⟨e, j⟩
    have he : e < loc.size := hbits (e, j) (List.mem_cons_self ..)
    have hrest : ∀ b ∈ rest, b.1 <
        (loc.set! e (if value then loc.getD e 0 ||| (1 <<< j) else clearBit (loc.getD e 0) j)).size := by
      simpa using fun b hb => hbits b (List.mem_cons_of_mem _ hb)
    rw [updateLoc, ih _ hrest, getD_set loc e d _ he]
    by_cases htail : (d, i) ∈ rest
    · simp [htail]
    · simp only [htail, if_false, List.mem_cons, Prod.mk.injEq]
      by_cases hed : e = d
      · subst e
        simp only [if_true]
        have hpow : (1 : Nat) <<< j = 2 ^ j := by simp [Nat.shiftLeft_eq]
        cases value <;> simp [clearBit_testBit, hpow, Nat.testBit_or, Nat.testBit_two_pow,
          eq_comm, Bool.or_comm]
      · have hde : d ≠ e := Ne.symm hed
        simp [hed, hde]

 theorem updateLoc_inv (P : Pre) (a : ByteArray) (loc : Array Nat)
    (value : Bool) (c : Nat) (hc : c < a.size)
    (hcol : ColumnBitsCorrect P c) (hloc : LocInv P a loc) :
    LocInv P (a.set! c (if value then 1 else 0))
      (updateLoc value (P.colBits.getD c []) loc) := by
  refine ⟨by simp [hloc.1], ?_⟩
  intro d hd i
  have hbits : ∀ b ∈ P.colBits.getD c [], b.1 < loc.size := by
    intro b hb
    rw [hloc.1]
    exact ((hcol b.1 b.2).mp hb).1
  rw [updateLoc_testBit value _ loc hbits d i, hloc.2 d hd i]
  simp only [hcol d i]
  rw [Fast.bget_set a c _ _ hc]
  by_cases hi : i < (P.touch.getD d #[]).size
  · by_cases hci : (P.touch.getD d #[]).getD i 0 = c
    · rw [if_pos ⟨hd, hi, hci⟩, if_pos hci.symm]
      simp only [hi, decide_true, Bool.true_and]
      cases value <;> rfl
    · rw [if_neg (fun h => hci h.2.2), if_neg (Ne.symm hci)]
  · rw [if_neg (fun h => hi h.2.1)]
    simp only [hi, decide_false, Bool.false_and]

 theorem initState_locInv (M : Mx) (P : Pre) (snap : Exec.Snap) :
    LocInv P (initState M P snap).avail (initState M P snap).loc :=
  initLoc_inv P snap.avail

 theorem select_locInv (M : Mx) (P : Pre) (c : Nat) (s : State)
    (hc : c < s.avail.size) (hcol : ColumnBitsCorrect P c)
    (hloc : LocInv P s.avail s.loc) :
    LocInv P (select M P c s).avail (select M P c s).loc := by
  change LocInv P (s.avail.set! c 0) (updateLocCached false (P.cachedBits.getD c []) s.loc)
  rw [updateLocCached_pre]
  exact updateLoc_inv P s.avail s.loc false c hc hcol hloc

 theorem deselect_locInv (M : Mx) (P : Pre) (c : Nat) (s : State)
    (hloc : LocInv P s.avail s.loc) :
    LocInv P (deselect M c s).avail (deselect M c s).loc := hloc

 theorem restoreOne_locInv (P : Pre) (c : Nat) (s : State)
    (hc : c < s.avail.size) (hcol : ColumnBitsCorrect P c)
    (hloc : LocInv P s.avail s.loc) :
    LocInv P (restoreOne P c s).avail (restoreOne P c s).loc := by
  change LocInv P (s.avail.set! c 1) (updateLocCached true (P.cachedBits.getD c []) s.loc)
  rw [updateLocCached_pre]
  exact updateLoc_inv P s.avail s.loc true c hc hcol hloc

 theorem restore_locInv (P : Pre) (cs : List Nat) (s : State)
    (hcs : ∀ c ∈ cs, c < s.avail.size ∧ ColumnBitsCorrect P c)
    (hloc : LocInv P s.avail s.loc) :
    LocInv P (restore P cs s).avail (restore P cs s).loc := by
  induction cs generalizing s with
  | nil => exact hloc
  | cons c cs ih =>
    have hc := hcs c (List.mem_cons_self ..)
    apply ih (restoreOne P c s)
    · intro d hd
      simpa [restoreOne] using hcs d (List.mem_cons_of_mem _ hd)
    · exact restoreOne_locInv P c s hc.1 hc.2 hloc

 theorem columnBits_correct (M : Mx) (P : Pre) (hwf : P.WF M)
    (c : Nat) (hc : c < M.n) : ColumnBitsCorrect P c := by
  intro d i
  simpa only [hwf.touch_size] using hwf.colBits_spec c hc d i

/-- Combined state invariant consumed by direct semantic node proofs. -/
def Inv (E : Cols) (P : Pre) (sel avail : Finset (Fin E.n)) (s : State) : Prop :=
  Rep E sel avail s ∧ LocInv P s.avail s.loc

 theorem initState_inv (E : Cols) (P : Pre) (snap : Exec.Snap)
    (sel avail : Finset (Fin E.n)) (hr : RepSnap E sel avail snap) :
    Inv E P sel avail (initState (ofCols E) P snap) :=
  ⟨initState_rep E _ P snap sel avail hr, initState_locInv _ P snap⟩

 theorem select_inv (E : Cols) (hwf : E.WF) (P : Pre) (hp : P.WF (ofCols E))
    {sel avail : Finset (Fin E.n)} (c : Fin E.n) (hc : c ∈ avail)
    (hdis : Disjoint sel avail) (s : State) (hr : Inv E P sel avail s) :
    Inv E P (insert c sel) (avail.erase c) (select (ofCols E) P c.val s) := by
  refine ⟨select_rep E hwf P c hc hdis s hr.1, ?_⟩
  apply select_locInv _ P c.val s _ (columnBits_correct _ P hp c.val c.isLt) hr.2
  have hsize : s.avail.size = E.n := hr.1.1.1
  omega

 theorem deselect_inv (E : Cols) (hwf : E.WF) (P : Pre)
    {sel avail previousAvail : Finset (Fin E.n)} (c : Fin E.n) (hc : c ∉ sel)
    (s previous : State) (hr : Inv E P (insert c sel) avail s)
    (hp : Inv E P sel previousAvail previous)
    (hchosen : s.chosen = c.val :: previous.chosen) :
    Inv E P sel avail (deselect (ofCols E) c.val s) :=
  ⟨deselect_rep E hwf c hc s previous hr.1 hp.1 hchosen,
    deselect_locInv _ P _ _ hr.2⟩

 theorem restore_inv (E : Cols) (P : Pre) (hp : P.WF (ofCols E))
    (sel avail : Finset (Fin E.n)) (cs : List (Fin E.n))
    (s : State) (hr : Inv E P sel avail s) :
    Inv E P sel (avail ∪ cs.toFinset) (restore P (cs.map Fin.val) s) := by
  refine ⟨restore_rep E P sel avail cs s hr.1, restore_locInv P _ s ?_ hr.2⟩
  intro c hc
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
  have hsize : s.avail.size = E.n := hr.1.1.1
  exact ⟨hsize.symm ▸ x.isLt, columnBits_correct _ P hp x.val x.isLt⟩

 theorem inv_chosen_length (E : Cols) (P : Pre) {sel avail : Finset (Fin E.n)}
    (s : State) (h : Inv E P sel avail s) : s.chosen.length = sel.card :=
  TwoLevel.chosen_card E h.1.2.1 h.1.2.2

 theorem setPos_inv (E : Cols) (P : Pre) {sel avail : Finset (Fin E.n)}
    (s : State) (p : Nat) (h : Inv E P sel avail s) : Inv E P sel avail (setPos p s) :=
  ⟨setPos_rep E s p h.1, h.2⟩

 theorem bump_inv (E : Cols) (P : Pre) {sel avail : Finset (Fin E.n)}
    (s : State) (h : Inv E P sel avail s) : Inv E P sel avail (bump s) :=
  ⟨bump_rep E s h.1, h.2⟩

#print axioms select_rep
#print axioms localMask_testBit
#print axioms clearBit_testBit
end CDCert.V3.Native
