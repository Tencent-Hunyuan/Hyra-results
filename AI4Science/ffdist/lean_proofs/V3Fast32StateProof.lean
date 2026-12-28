import V3Fast32State
import V3Fast32SetupProof
import V3NativeStateProof
import V3NativeSlackProof

namespace CDCert.V3.Fast32
open CDCert.Fast CDCert.TwoLevel

/-- Fast local words equal the exact native domain masks at every detector. -/
def LocEq {m : Nat} (fast : Vec UInt32 m) (slow : Array Nat) : Prop :=
  slow.size = m ∧ ∀ d (hd : d < m), (fast.get d hd).toNat = slow.getD d 0

/-- The native state is an erased proof witness. No availability/syndrome array
 or native projection is stored or maintained by the fast runtime. -/
structure Bridge (M : Mx) (_N : Native.Pre) (w : Nat)
    (fast : State M.m) (slow : Native.State) : Prop where
  loc : LocEq fast.loc slow.loc
  synd : ExecP6.SyndInv6 M.m slow.synd fast.s0 fast.s1 fast.s2
  clean : ExecP6.SyndClean6 M.m fast.s0 fast.s1 fast.s2
  odd : ExecP2.SyndOddInv M slow.synd slow.odd
  chosen : ExecP6.ChosenInv6 w fast.chosenBuf slow.chosen
  logm : fast.logm.toNat = slow.logm
  pos : fast.pos.toNat = slow.pos
  nodes : fast.nodes.toNat = slow.nodes
  ok : fast.ok = slow.ok

/-- Direct native semantic state with the machine-word representation bridge. -/
def Inv (E : Cols) (N : Native.Pre) (_P : Pre (ofCols E).m (ofCols E).n)
    (sel avail : Finset (Fin E.n)) (w : Nat) (fast : State (ofCols E).m) : Prop :=
  ∃ slow, Native.Inv E N sel avail slow ∧ Bridge (ofCols E) N w fast slow

/-- Only the live root-first prefix is semantically meaningful. Descendants may
 overwrite later slots and reuse the allocation. -/
def PrefixEq {m : Nat} (w : Nat) (s t : State m) : Prop :=
  s.chosenBuf.size = t.chosenBuf.size ∧
    ∀ i < w, s.chosenBuf.getD i 0 = t.chosenBuf.getD i 0

 theorem PrefixEq.refl {m : Nat} (w : Nat) (s : State m) : PrefixEq w s s := by
  exact ⟨rfl, fun _ _ => rfl⟩

 theorem PrefixEq.trans {m : Nat} {w : Nat} {s t u : State m}
    (hst : PrefixEq w s t) (htu : PrefixEq w t u) : PrefixEq w s u := by
  exact ⟨hst.1.trans htu.1, fun i hi => (hst.2 i hi).trans (htu.2 i hi)⟩

 theorem PrefixEq.symm {m : Nat} {w : Nat} {s t : State m}
    (h : PrefixEq w s t) : PrefixEq w t s :=
  ⟨h.1.symm, fun i hi => (h.2 i hi).symm⟩

 theorem PrefixEq.mono {m : Nat} {w v : Nat} {s t : State m}
    (h : PrefixEq w s t) (hv : v ≤ w) : PrefixEq v s t := by
  exact ⟨h.1, fun i hi => h.2 i (by omega)⟩

 theorem nat_u32 (x : Nat) (hx : x < 2 ^ 32) : x.toUInt32.toNat = x := by
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt hx

 theorem nat_u64 (x : Nat) (hx : x < 2 ^ 64) : x.toUInt64.toNat = x := by
  simp only [Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hx

 theorem u32_clear_toNat (x b : UInt32) :
    (x &&& (~~~b)).toNat = x.toNat ^^^ (x.toNat &&& b.toNat) := by
  have h : x &&& (~~~b) = x ^^^ (x &&& b) := by
    apply UInt32.eq_of_toBitVec_eq
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_xor]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor]
    cases x.toBitVec[i] <;> cases b.toBitVec[i] <;> rfl
  rw [h, UInt32.toNat_xor, UInt32.toNat_and]

 theorem array_getD_set (a : Array Nat) (i j value : Nat) (hi : i < a.size) :
    (a.set! i value).getD j 0 = if i = j then value else a.getD j 0 := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst j
    simp [hi]
  · simp [h]

 theorem LocEq.set {m : Nat} {fast : Vec UInt32 m} {slow : Array Nat}
    (h : LocEq fast slow) (d : Fin m) (x : UInt32) (y : Nat) (hxy : x.toNat = y) :
    LocEq (fast.set d.val x d.isLt) (slow.set! d.val y) := by
  refine ⟨by simpa using h.1, ?_⟩
  intro e he
  rw [ExecP6.vec_get_set, array_getD_set slow d.val e y (by rw [h.1]; exact d.isLt)]
  by_cases hde : d.val = e
  · simp [hde, hxy]
  · simp [hde, h.2 e he]

/-- Proof model of the native one-hot update loop. -/
def updateMasks (value : Bool) : List (Nat × Nat) → Array Nat → Array Nat
  | [], loc => loc
  | (d, bit) :: rest, loc =>
    let old := loc.getD d 0
    let next := if value then old ||| bit else old ^^^ (old &&& bit)
    updateMasks value rest (loc.set! d next)

 theorem updateMasks_map (value : Bool) (bits : List (Nat × Nat)) (loc : Array Nat) :
    updateMasks value (bits.map (fun bit => (bit.1, 1 <<< bit.2))) loc =
      Native.updateLoc value bits loc := by
  induction bits generalizing loc with
  | nil => rfl
  | cons bit bits ih =>
    simp only [List.map_cons, updateMasks, Native.updateLoc, Native.clearBit]
    exact ih _

 theorem clearCSR_locEq {m n : Nat} (P : Pre m n) (idx stop : Nat)
    (hstop : stop ≤ P.csrLen) (fast : Vec UInt32 m) (slow : Array Nat)
    (hloc : LocEq fast slow) :
    LocEq (clearCSR P idx stop hstop fast)
      (updateMasks false (csrEntries P idx stop hstop) slow) := by
  by_cases hi : idx < stop
  · rw [clearCSR, dif_pos hi, csrEntries, dif_pos hi]
    simp only [updateMasks, Bool.false_eq_true, if_false]
    apply clearCSR_locEq
    apply hloc.set
    rw [u32_clear_toNat, hloc.2]
  · rw [clearCSR, dif_neg hi, csrEntries, dif_neg hi, updateMasks]
    exact hloc
termination_by stop - idx

 theorem restoreCSR_locEq {m n : Nat} (P : Pre m n) (idx stop : Nat)
    (hstop : stop ≤ P.csrLen) (fast : Vec UInt32 m) (slow : Array Nat)
    (hloc : LocEq fast slow) :
    LocEq (restoreCSR P idx stop hstop fast)
      (updateMasks true (csrEntries P idx stop hstop) slow) := by
  by_cases hi : idx < stop
  · rw [restoreCSR, dif_pos hi, csrEntries, dif_pos hi]
    simp only [updateMasks, if_true]
    apply restoreCSR_locEq
    apply hloc.set
    rw [UInt32.toNat_or, hloc.2]
  · rw [restoreCSR, dif_neg hi, csrEntries, dif_neg hi, updateMasks]
    exact hloc
termination_by stop - idx

 theorem clearColumn_locEq (M : Mx) (N : Native.Pre) (P : Pre M.m M.n)
    (hp : TablesOK M N P) (fast : Vec UInt32 M.m) (slow : Array Nat)
    (hloc : LocEq fast slow) (c : Fin M.n) :
    let info := P.colInfo.get c.val c.isLt
    LocEq (clearCSR P info.start info.stop (P.hcolStop c) fast)
      (Native.updateLoc false (N.colBits.getD c.val []) slow) := by
  have h := clearCSR_locEq P (P.colInfo.get c.val c.isLt).start (P.colInfo.get c.val c.isLt).stop (P.hcolStop c) fast slow hloc
  rwa [csr_exact M N P hp c, updateMasks_map] at h

 theorem restoreColumn_locEq (M : Mx) (N : Native.Pre) (P : Pre M.m M.n)
    (hp : TablesOK M N P) (fast : Vec UInt32 M.m) (slow : Array Nat)
    (hloc : LocEq fast slow) (c : Fin M.n) :
    let info := P.colInfo.get c.val c.isLt
    LocEq (restoreCSR P info.start info.stop (P.hcolStop c) fast)
      (Native.updateLoc true (N.colBits.getD c.val []) slow) := by
  have h := restoreCSR_locEq P (P.colInfo.get c.val c.isLt).start (P.colInfo.get c.val c.isLt).stop (P.hcolStop c) fast slow hloc
  rwa [csr_exact M N P hp c, updateMasks_map] at h

 theorem localMask_lt (a : ByteArray) (xs : List Nat) :
    Native.localMask a xs < 2 ^ xs.length := by
  have heq : Native.localMask a xs = ExecF.pmask (fun c => a.get! c == 1) xs := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Native.localMask_testBit, Native.pmask_testBit]
  rw [heq]
  exact ExecF.pmask_lt _ _

 theorem initState_inv (E : Cols) (N : Native.Pre) (P : Pre (ofCols E).m (ofCols E).n)
    (hp : N.WF (ofCols E)) (sel avail : Finset (Fin E.n)) (snap : Exec.Snap)
    (hr : RepSnap E sel avail snap) (cap : Nat)
    (hmax : N.maxTouch ≤ 32) (hm : E.m ≤ 192) (hn : E.n < 2 ^ 31)
    (hlog : snap.logm < 2 ^ 64) (hcap : snap.chosen.length ≤ cap)
    (hsy : ExecP6.syndOKAux snap.synd E.m snap.odd = true) :
    Inv E N P sel avail snap.chosen.length (initState (ofCols E) N snap cap) := by
  refine ⟨Native.initState (ofCols E) N snap, Native.initState_inv E N snap sel avail hr, ?_⟩
  have hchosen : ∀ c ∈ snap.chosen, c < 2 ^ 31 := by
    intro c hc
    obtain ⟨x, _, rfl⟩ := (hr.2.2 c).mp hc
    exact x.isLt.trans hn
  have hch := (ExecP6.initChosenBuf_spec cap snap.chosen hcap hchosen).1
  have hsyn := ExecP6.initSynd3_spec E.m hm snap.synd
  have hsy' := ExecP6.syndOKAux_sound snap.synd E.m snap.odd hsy
  refine ⟨?_, hsyn.1, hsyn.2, ?_, hch, nat_u64 _ hlog, rfl, rfl, rfl⟩
  · refine ⟨by simp [Native.initState, Native.initLoc, hp.touch_size], ?_⟩
    intro d hd
    have hdN : d < N.touch.size := by rw [hp.touch_size]; exact hd
    have hlen : (N.touch.getD d #[]).toList.length ≤ 32 := by
      simpa using (hp.maxTouch_bound d hd).trans hmax
    have hlt : Native.localMask snap.avail (N.touch.getD d #[]).toList < 2 ^ 32 :=
      (localMask_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) hlen)
    change ((Vec.ofFn (fun d : Fin (ofCols E).m =>
      (Native.localMask snap.avail (N.touch.getD d.val #[]).toList).toUInt32)).get d hd).toNat = _
    rw [ExecP6.vec_get_ofFn, nat_u32 _ hlt]
    simp [Native.initState, Native.initLoc, Array.getD_eq_getD_getElem?, hdN]
  · exact ⟨hr.1.2.1, hsy'.1, hsy'.2⟩

 theorem Bridge.setPos (M : Mx) (N : Native.Pre) (w : Nat)
    (s : State M.m) (t : Native.State) (h : Bridge M N w s t) (p : UInt32) :
    Bridge M N w (setPos p s) (Native.setPos p.toNat t) :=
  ⟨h.loc, h.synd, h.clean, h.odd, h.chosen, h.logm, rfl, h.nodes, h.ok⟩

 theorem setPos_inv (E : Cols) (N : Native.Pre) (P : Pre (ofCols E).m (ofCols E).n)
    {sel avail : Finset (Fin E.n)} {w : Nat} (s : State (ofCols E).m)
    (h : Inv E N P sel avail w s) (p : UInt32) : Inv E N P sel avail w (setPos p s) := by
  obtain ⟨t, ht, hb⟩ := h
  exact ⟨Native.setPos p.toNat t, Native.setPos_inv E N t p.toNat ht, Bridge.setPos _ _ _ _ _ hb p⟩

 theorem Bridge.fail (M : Mx) (N : Native.Pre) (w : Nat)
    (s : State M.m) (t : Native.State) (h : Bridge M N w s t) :
    Bridge M N w (fail s) (Native.fail t) :=
  ⟨h.loc, h.synd, h.clean, h.odd, h.chosen, h.logm, h.pos, h.nodes, rfl⟩

 theorem fail_inv (E : Cols) (N : Native.Pre) (P : Pre (ofCols E).m (ofCols E).n)
    {sel avail : Finset (Fin E.n)} {w : Nat} (s : State (ofCols E).m)
    (h : Inv E N P sel avail w s) : Inv E N P sel avail w (fail s) := by
  obtain ⟨t, ht, hb⟩ := h
  exact ⟨Native.fail t, ⟨Native.fail_rep E t ht.1, ht.2⟩, Bridge.fail _ _ _ _ _ hb⟩

 theorem Bridge.bump (M : Mx) (N : Native.Pre) (w : Nat)
    (s : State M.m) (t : Native.State) (h : Bridge M N w s t)
    (hmax : s.nodes ≠ 0xFFFFFFFFFFFFFFFF) :
    Bridge M N w (bump s) (Native.bump t) := by
  have hne : s.nodes.toNat ≠ 18446744073709551615 := by
    intro heq
    apply hmax
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    exact heq
  have hlt := UInt64.toNat_lt s.nodes
  have hadd : (s.nodes + 1).toNat = t.nodes + 1 := by
    rw [UInt64.toNat_add]
    change (s.nodes.toNat + 1) % 18446744073709551616 = t.nodes + 1
    rw [Nat.mod_eq_of_lt (by omega), h.nodes]
  rw [Fast32.bump, if_neg (by simpa using hmax)]
  exact ⟨h.loc, h.synd, h.clean, h.odd, h.chosen, h.logm, h.pos, hadd, h.ok⟩

 theorem bump_inv (E : Cols) (N : Native.Pre) (P : Pre (ofCols E).m (ofCols E).n)
    {sel avail : Finset (Fin E.n)} {w : Nat} (s : State (ofCols E).m)
    (h : Inv E N P sel avail w s) : Inv E N P sel avail w (bump s) := by
  by_cases hmax : s.nodes = 0xFFFFFFFFFFFFFFFF
  · simpa [bump, hmax] using fail_inv E N P s h
  · obtain ⟨t, ht, hb⟩ := h
    exact ⟨Native.bump t, Native.bump_inv E N t ht, Bridge.bump _ _ _ _ _ hb hmax⟩

 theorem setPos_prefix {m : Nat} (w : Nat) (p : UInt32) (s : State m) :
    PrefixEq w (setPos p s) s := ⟨rfl, fun _ _ => rfl⟩

 theorem fail_prefix {m : Nat} (w : Nat) (s : State m) :
    PrefixEq w (fail s) s := ⟨rfl, fun _ _ => rfl⟩

 theorem bump_prefix {m : Nat} (w : Nat) (s : State m) :
    PrefixEq w (bump s) s := by
  unfold bump
  split <;> exact ⟨rfl, fun _ _ => rfl⟩

 theorem flip_synd (E : Cols) (hwf : E.WF) (N : Native.Pre)
    (P : Pre (ofCols E).m (ofCols E).n) (hp : TablesOK (ofCols E) N P)
    (hm : E.m ≤ 192) (w : Nat) (s : State (ofCols E).m) (t : Native.State)
    (h : Bridge (ofCols E) N w s t) (c : Fin (ofCols E).n) :
    let info := P.colInfo.get c.val c.isLt
    let res := Fast.flipDets ((ofCols E).supp.getD c.val []) t.synd t.odd
    ExecP6.SyndInv6 (ofCols E).m res.1 (s.s0 ^^^ info.s0) (s.s1 ^^^ info.s1) (s.s2 ^^^ info.s2) ∧
    ExecP6.SyndClean6 (ofCols E).m (s.s0 ^^^ info.s0) (s.s1 ^^^ info.s1) (s.s2 ^^^ info.s2) ∧
    ExecP2.SyndOddInv (ofCols E) res.1 res.2 := by
  have hm' : (ofCols E).m ≤ 192 := hm
  have hnd := (hwf.2.2.1 c.val c.isLt).1
  have hlt := (hwf.2.2.1 c.val c.isLt).2
  have ⟨hodd, hget⟩ := ExecP2.flipDets_spec (ofCols E)
    ((ofCols E).supp.getD c.val []) t.synd t.odd hnd hlt h.odd
  refine ⟨fun d hd => ?_, fun d hdm hd192 => ?_, hodd⟩
  · rw [ExecP6.syndBit_xor _ _ _ _ _ _ d (by omega), h.synd d hd]
    have hdconv : d.toNat.toUInt32 = d := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      exact nat_u32 _ (UInt32.toNat_lt d)
    have hinfo := synd_exact (ofCols E) N P hp c d.toNat (by omega)
    dsimp only [syndBit] at hinfo
    rw [hdconv] at hinfo
    rw [hinfo, hget d.toNat hd]
    have hbit := h.odd.2.1 d.toNat hd
    by_cases hmem : d.toNat ∈ (ofCols E).supp.getD c.val []
    · have hc : ((ofCols E).supp.getD c.val []).contains d.toNat = true :=
        List.contains_iff_mem.mpr hmem
      rw [if_pos hc, decide_eq_true hmem]
      rcases hbit with h0 | h1
      · simp [h0]
      · simp [h1]
    · have hc : ((ofCols E).supp.getD c.val []).contains d.toNat = false := by
        cases hx : ((ofCols E).supp.getD c.val []).contains d.toNat
        · rfl
        · exact False.elim (hmem (List.contains_iff_mem.mp hx))
      rw [if_neg (by rw [hc]; decide), decide_eq_false hmem, Bool.xor_false]
  · have hdt : d.toUInt32.toNat = d := nat_u32 _ (by omega)
    have hinfo := synd_exact (ofCols E) N P hp c d hd192
    dsimp only [syndBit] at hinfo
    rw [ExecP6.syndBit_xor _ _ _ _ _ _ d.toUInt32 (by omega), h.clean d hdm hd192, hinfo]
    have hnmem : ¬d ∈ (ofCols E).supp.getD c.val [] := by
      intro hmem
      have hdm' : E.m ≤ d := hdm
      have := hlt d hmem
      omega
    rw [decide_eq_false hnmem]
    rfl

 theorem array_u32_getD_set (a : Array UInt32) (i j : Nat) (value : UInt32) (hi : i < a.size) :
    (a.set! i value).getD j 0 = if i = j then value else a.getD j 0 := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
    Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst j
    simp [hi]
  · simp [h]

 theorem chosen_set (w : Nat) (buf : Array UInt32) (chosen : List Nat)
    (h : ExecP6.ChosenInv6 w buf chosen) (c : Nat) (hc : c < 2 ^ 32)
    (hcap : w < buf.size) :
    ExecP6.ChosenInv6 (w + 1) (buf.set! w c.toUInt32) (c :: chosen) := by
  refine ⟨by simp; omega, by simp [h.2.1], ?_⟩
  intro i hi
  rw [array_u32_getD_set buf w i c.toUInt32 hcap]
  by_cases hwi : w = i
  · subst i
    rw [if_pos rfl, nat_u32 c hc, List.reverse_cons]
    rw [List.getD_eq_getElem _ _ (by simp [h.2.1]),
      List.getElem_append_right (by simp [h.2.1])]
    simp [h.2.1]
  · rw [if_neg hwi, h.2.2 i (by omega), List.reverse_cons]
    have hi_len : i < chosen.reverse.length := by simp [h.2.1]; omega
    have hi_app : i < (chosen.reverse ++ [c]).length := by simp [h.2.1]; omega
    rw [List.getD_eq_getElem _ _ hi_app, List.getD_eq_getElem _ _ hi_len]
    exact (List.getElem_append_left hi_len).symm

 theorem chosen_tail (w : Nat) (buf : Array UInt32) (c : Nat) (chosen : List Nat)
    (h : ExecP6.ChosenInv6 (w + 1) buf (c :: chosen)) :
    ExecP6.ChosenInv6 w buf chosen := by
  have hlen : chosen.length = w := by have := h.2.1; simp only [List.length_cons] at this; omega
  refine ⟨by have := h.1; omega, hlen, ?_⟩
  intro i hi
  rw [h.2.2 i (by omega), List.reverse_cons]
  have hi_len : i < chosen.reverse.length := by simpa [hlen] using hi
  rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
    List.getD_eq_getElem _ _ hi_len, List.getElem_append_left hi_len]

 theorem chosen_eq_of_prefix (M : Mx) (N : Native.Pre) (w : Nat)
    (s s' : State M.m) (t t' : Native.State)
    (h : Bridge M N w s t) (h' : Bridge M N w s' t') (hp : PrefixEq w s s') :
    t.chosen = t'.chosen := by
  apply List.reverse_injective
  apply List.ext_getElem
  · simp [h.chosen.2.1, h'.chosen.2.1]
  · intro i hi hi'
    have hiw : i < w := by simpa [h.chosen.2.1] using hi
    rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hi',
      ← h.chosen.2.2 i hiw, ← h'.chosen.2.2 i hiw, hp.2 i hiw]

 theorem Bridge.select (E : Cols) (hwf : E.WF) (N : Native.Pre)
    (P : Pre (ofCols E).m (ofCols E).n) (hp : TablesOK (ofCols E) N P)
    (hm : E.m ≤ 192) (w : Nat) (s : State (ofCols E).m) (t : Native.State)
    (h : Bridge (ofCols E) N w s t) (c : Fin (ofCols E).n)
    (hc : c.val < 2 ^ 32) (hcap : w < s.chosenBuf.size) :
    Bridge (ofCols E) N (w + 1) (select P w c s) (Native.select (ofCols E) N c.val t) := by
  have hflip := flip_synd E hwf N P hp hm w s t h c
  have hloc := clearColumn_locEq (ofCols E) N P hp s.loc t.loc h.loc c
  have hch := chosen_set w s.chosenBuf t.chosen h.chosen c.val hc hcap
  have hlog : (s.logm ^^^ (P.colInfo.get c.val c.isLt).lab).toNat =
      t.logm ^^^ (ofCols E).lab.getD c.val 0 := by
    rw [UInt64.toNat_xor, h.logm, lab_exact (ofCols E) N P hp c]
  cases s
  refine ⟨?_, hflip.1, hflip.2.1, hflip.2.2, hch, hlog, h.pos, h.nodes, h.ok⟩
  · simpa only [Fast32.select, Native.select, Native.toggle, Native.disable,
      Native.updateLocCached_pre] using hloc

 theorem Bridge.deselect (E : Cols) (hwf : E.WF) (N : Native.Pre)
    (P : Pre (ofCols E).m (ofCols E).n) (hp : TablesOK (ofCols E) N P)
    (hm : E.m ≤ 192) (w : Nat) (s : State (ofCols E).m) (t : Native.State)
    (h : Bridge (ofCols E) N (w + 1) s t) (c : Fin (ofCols E).n) :
    Bridge (ofCols E) N w (deselect P c s) (Native.deselect (ofCols E) c.val t) := by
  have hflip := flip_synd E hwf N P hp hm (w + 1) s t h c
  have hch : ExecP6.ChosenInv6 w s.chosenBuf t.chosen.tail := by
    cases heq : t.chosen with
    | nil =>
      have hlen := h.chosen.2.1
      rw [heq] at hlen
      simp at hlen
    | cons d ds =>
      simpa only [heq, List.tail_cons] using
        chosen_tail w s.chosenBuf d ds (by simpa only [heq] using h.chosen)
  have hlog : (s.logm ^^^ (P.colInfo.get c.val c.isLt).lab).toNat =
      t.logm ^^^ (ofCols E).lab.getD c.val 0 := by
    rw [UInt64.toNat_xor, h.logm, lab_exact (ofCols E) N P hp c]
  cases s
  exact ⟨h.loc, hflip.1, hflip.2.1, hflip.2.2, hch, hlog, h.pos, h.nodes, h.ok⟩

 theorem Bridge.restoreOne (M : Mx) (N : Native.Pre) (P : Pre M.m M.n)
    (hp : TablesOK M N P) (w : Nat) (s : State M.m) (t : Native.State)
    (h : Bridge M N w s t) (c : Fin M.n) :
    Bridge M N w (restoreOne P c s) (Native.restoreOne N c.val t) := by
  refine ⟨?_, h.synd, h.clean, h.odd, h.chosen, h.logm, h.pos, h.nodes, h.ok⟩
  simpa only [Fast32.restoreOne, Native.restoreOne, Native.updateLocCached_pre] using
    restoreColumn_locEq M N P hp s.loc t.loc h.loc c

 theorem select_inv (E : Cols) (hwf : E.WF) (N : Native.Pre) (hN : N.WF (ofCols E))
    (P : Pre (ofCols E).m (ofCols E).n) (hp : TablesOK (ofCols E) N P)
    (hm : E.m ≤ 192) (hn : E.n < 2 ^ 32)
    {sel avail : Finset (Fin E.n)} (w : Nat) (s : State (ofCols E).m)
    (h : Inv E N P sel avail w s) (c : Fin E.n) (hc : c ∈ avail)
    (hdis : Disjoint sel avail) (hcap : w < s.chosenBuf.size) :
    Inv E N P (insert c sel) (avail.erase c) (w + 1) (select P w c s) := by
  obtain ⟨t, ht, hb⟩ := h
  exact ⟨Native.select (ofCols E) N c.val t,
    Native.select_inv E hwf N hN c hc hdis t ht,
    Bridge.select E hwf N P hp hm w s t hb c (c.isLt.trans hn) hcap⟩

 theorem deselect_inv (E : Cols) (hwf : E.WF) (N : Native.Pre)
    (P : Pre (ofCols E).m (ofCols E).n) (hp : TablesOK (ofCols E) N P)
    (hm : E.m ≤ 192) (hn : E.n < 2 ^ 32)
    {sel avail previousAvail : Finset (Fin E.n)} (w : Nat)
    (s previous : State (ofCols E).m) (c : Fin E.n)
    (h : Inv E N P (insert c sel) avail (w + 1) s)
    (hprev : Inv E N P sel previousAvail w previous)
    (hc : c ∉ sel) (hcap : w < previous.chosenBuf.size)
    (hprefix : PrefixEq (w + 1) s (select P w c previous)) :
    Inv E N P sel avail w (deselect P c s) := by
  obtain ⟨t, ht, hb⟩ := h
  obtain ⟨u, hu, hbu⟩ := hprev
  have hbsel := Bridge.select E hwf N P hp hm w previous u hbu c (c.isLt.trans hn) hcap
  have hchosen := chosen_eq_of_prefix (ofCols E) N (w + 1) s _ t _ hb hbsel hprefix
  rw [Native.select_chosen] at hchosen
  exact ⟨Native.deselect (ofCols E) c.val t,
    Native.deselect_inv E hwf N c hc t u ht hu hchosen,
    Bridge.deselect E hwf N P hp hm w s t hb c⟩

 theorem restoreOne_inv (E : Cols) (N : Native.Pre) (hN : N.WF (ofCols E))
    (P : Pre (ofCols E).m (ofCols E).n) (hp : TablesOK (ofCols E) N P)
    {sel avail : Finset (Fin E.n)} (w : Nat) (s : State (ofCols E).m)
    (h : Inv E N P sel avail w s) (c : Fin E.n) :
    Inv E N P sel (insert c avail) w (restoreOne P c s) := by
  obtain ⟨t, ht, hb⟩ := h
  refine ⟨Native.restoreOne N c.val t, ?_, Bridge.restoreOne _ _ P hp w s t hb c⟩
  simpa [Native.restore] using Native.restore_inv E N hN sel avail [c] t ht

 theorem select_prefix {m n : Nat} (P : Pre m n) (w : Nat) (c : Fin n) (s : State m)
    (hcap : w < s.chosenBuf.size) : PrefixEq w (select P w c s) s := by
  cases s
  refine ⟨by simp [select], ?_⟩
  intro i hi
  simp only [select]
  rw [array_u32_getD_set _ _ _ _ hcap, if_neg (by omega)]

 theorem deselect_prefix {m n : Nat} (P : Pre m n) (w : Nat) (c : Fin n) (s : State m) :
    PrefixEq w (deselect P c s) s := by
  cases s
  exact ⟨rfl, fun _ _ => rfl⟩

 theorem restoreOne_prefix {m n : Nat} (P : Pre m n) (w : Nat) (c : Fin n) (s : State m) :
    PrefixEq w (restoreOne P c s) s := ⟨rfl, fun _ _ => rfl⟩

 theorem inv_card (E : Cols) (N : Native.Pre) (P : Pre (ofCols E).m (ofCols E).n)
    {sel avail : Finset (Fin E.n)} {w : Nat} {s : State (ofCols E).m}
    (h : Inv E N P sel avail w s) : w = sel.card := by
  obtain ⟨t, ht, hb⟩ := h
  exact hb.chosen.2.1.symm.trans (Native.inv_chosen_length E N t ht)

end CDCert.V3.Fast32
