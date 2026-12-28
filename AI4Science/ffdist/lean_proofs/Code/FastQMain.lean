/- QF1 / QF2 : the fast L1q search refines the frozen one (levers 1–4 + the lazy logical mask). -/
import Code.FastQSetup
import TwoLevel.FastMainF

namespace CDCert.Code.ExecQF
open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF CDCert.Code.Exec

section
variable (M : Mx) (b0 w0 : Nat)

/-- The frozen state a fast state stands for: the logical mask rebuilt from the newest chosen columns. -/
def fixL (st : St1) : St1 := { st with logm := logmOf M b0 (st.chosen.take (st.chosen.length - w0)) }

@[simp] lemma fixL_pos (st : St1) : (fixL M b0 w0 st).pos = st.pos := rfl
@[simp] lemma fixL_avail (st : St1) : (fixL M b0 w0 st).avail = st.avail := rfl
@[simp] lemma fixL_synd (st : St1) : (fixL M b0 w0 st).synd = st.synd := rfl
@[simp] lemma fixL_seen (st : St1) : (fixL M b0 w0 st).seen = st.seen := rfl
@[simp] lemma fixL_odd (st : St1) : (fixL M b0 w0 st).odd = st.odd := rfl
@[simp] lemma fixL_chosen (st : St1) : (fixL M b0 w0 st).chosen = st.chosen := rfl
@[simp] lemma fixL_logm (st : St1) : (fixL M b0 w0 st).logm = logmOf M b0 (st.chosen.take (st.chosen.length - w0)) := rfl
lemma selL_seen (c : Nat) (st : St1) : (selL M c st).seen = st.seen := by obtain ⟨⟩ := st; rfl
lemma selL_chosen (c : Nat) (st : St1) : (selL M c st).chosen = c :: st.chosen := by obtain ⟨⟩ := st; rfl
lemma deselL_seen (c : Nat) (st : St1) : (deselL M c st).seen = st.seen := by obtain ⟨⟩ := st; rfl
lemma deselL_chosen (c : Nat) (st : St1) : (deselL M c st).chosen = st.chosen.tail := by obtain ⟨⟩ := st; rfl

lemma logmOf_xor : ∀ (l : List Nat) (b x : Nat), logmOf M (b ^^^ x) l = logmOf M b l ^^^ x := by
  intro l; induction l with
  | nil => intro b x; rfl
  | cons c cs ih =>
    intro b x
    simp only [logmOf]
    rw [← ih, Nat.xor_assoc, Nat.xor_comm x, ← Nat.xor_assoc]

lemma fixL_bump (st : St1) : bump1 (fixL M b0 w0 st) = fixL M b0 w0 (bump1 st) := rfl
lemma fixL_setPos (p : Nat) (st : St1) : setPos1 p (fixL M b0 w0 st) = fixL M b0 w0 (setPos1 p st) := rfl

lemma fixL_restore : ∀ (cs : List Nat) (st : St1), restore1 cs (fixL M b0 w0 st) = fixL M b0 w0 (restore1 cs st) := by
  intro cs; induction cs with
  | nil => intro st; rfl
  | cons c cs ih => intro st; simp only [restore1]; exact ih { st with avail := st.avail.set! c 1 }

lemma fixL_hide : ∀ (cs : List Nat) (st : St1), hideCols cs (fixL M b0 w0 st) = fixL M b0 w0 (hideCols cs st) := by
  intro cs; induction cs with
  | nil => intro st; rfl
  | cons c cs ih => intro st; simp only [hideCols]; exact ih { st with avail := st.avail.set! c 0 }

lemma restore_chosen : ∀ (cs : List Nat) (st : St1), (restore1 cs st).chosen = st.chosen := by
  intro cs; induction cs with
  | nil => intro st; rfl
  | cons c cs ih => intro st; simp only [restore1]; rw [ih]

lemma hide_chosen : ∀ (cs : List Nat) (st : St1), (hideCols cs st).chosen = st.chosen := by
  intro cs; induction cs with
  | nil => intro st; rfl
  | cons c cs ih => intro st; simp only [hideCols]; rw [ih]

lemma restore_seen' : ∀ (cs : List Nat) (st : St1), (restore1 cs st).seen = st.seen := restore1_seen

lemma hide_seen : ∀ (cs : List Nat) (st : St1), (hideCols cs st).seen = st.seen := by
  intro cs; induction cs with
  | nil => intro st; rfl
  | cons c cs ih => intro st; simp only [hideCols]; rw [ih]

lemma fixL_sel (c : Nat) (st : St1) (hw : w0 ≤ st.chosen.length) :
    sel1 M c (fixL M b0 w0 st) = fixL M b0 w0 (selL M c st) := by
  obtain ⟨avail, synd, seen, odd, logm, chosen, pos, nodes, cuts⟩ := st
  simp only at hw
  have ht : (c :: chosen).take ((c :: chosen).length - w0) = c :: chosen.take (chosen.length - w0) := by
    rw [List.length_cons, show chosen.length + 1 - w0 = (chosen.length - w0) + 1 by omega, List.take_succ_cons]
  simp only [sel1, selL, fixL, ht, logmOf, logmOf_xor]

lemma fixL_desel (c : Nat) (st : St1) (ch : List Nat) (hch : st.chosen = c :: ch) (hw : w0 ≤ ch.length) :
    desel1 M c (fixL M b0 w0 st) = fixL M b0 w0 (deselL M c st) := by
  obtain ⟨avail, synd, seen, odd, logm, chosen, pos, nodes, cuts⟩ := st
  simp only at hch; subst hch
  have ht : (c :: ch).take ((c :: ch).length - w0) = c :: ch.take (ch.length - w0) := by
    rw [List.length_cons, show ch.length + 1 - w0 = (ch.length - w0) + 1 by omega, List.take_succ_cons]
  simp only [desel1, deselL, fixL, ht, logmOf, logmOf_xor, List.tail_cons, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
end

section
variable (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)
  (cutsOK : Bool) (grp : Array Nat) (mem : Array (List Nat)) (b0 w0 : Nat)

mutual
theorem node1q_ref (hwf : E.WF) (fuel : Nat) (st st' : St1) (hz : st.seen = ZS E) (hw : w0 ≤ st.chosen.length)
    (h : ExecQF.node1q (mkPre (ofCols E)) (ofCols E) W G list data cutsOK grp mem b0 w0 fuel st = some st') :
    st'.seen = ZS E ∧ st'.chosen = st.chosen ∧
      Exec.node1q (ofCols E) (incOf (ofCols E)) W G list data cutsOK grp mem fuel (fixL (ofCols E) b0 w0 st) =
        some (fixL (ofCols E) b0 w0 st') := by
  rw [ExecQF.node1q] at h
  rw [Exec.node1q, fixL_bump]
  have hzp : ∀ p, (setPos1 p (bump1 st)).seen = ZS E := fun _ => hz
  have hcp : ∀ p, (setPos1 p (bump1 st)).chosen = st.chosen := fun _ => rfl
  simp only [fixL_pos, fixL_avail, fixL_synd, fixL_odd, fixL_chosen, fixL_logm]
  by_cases hpos : (bump1 st).pos < data.size
  swap
  · rw [if_neg hpos] at h; exact absurd h (by simp)
  rw [if_pos hpos] at h ⊢
  dsimp only at h ⊢
  by_cases h66 : (data.get! (bump1 st).pos).toNat = 66
  · rw [if_pos h66] at h ⊢
    rw [rdvF_eq] at h
    split at h
    · exact absurd h (by simp)
    rename_i d p2 hrd
    try simp only [hrd]
    by_cases hc : (decide (d < (ofCols E).m) && (bump1 st).synd.get! d == 1) = true
    swap
    · rw [if_neg hc] at h; exact absurd h (by simp)
    rw [if_pos hc] at h ⊢
    split at h
    · exact absurd h (by simp)
    rename_i f
    cases hk : ExecQF.kids1q (mkPre (ofCols E)) (ofCols E) W G list data cutsOK grp mem b0 w0 f
        (List.filter (fun c => (bump1 st).avail.get! c == 1) ((ofCols E).touch.getD d [])) (setPos1 p2 (bump1 st)) with
    | none => simp only [hk] at h; exact absurd h (by simp)
    | some st2 =>
    simp only [hk] at h
    obtain ⟨hz2, hc2, hk'⟩ := kids1q_ref hwf f _ (setPos1 p2 (bump1 st)) st2 (hzp p2) (by rw [hcp]; exact hw) hk
    rw [fixL_setPos]
    simp only [hk']
    obtain rfl := (Option.some.inj h).symm
    refine ⟨by rw [restore1_seen]; exact hz2, by rw [restore_chosen, hc2]; rfl, ?_⟩
    rw [fixL_restore]
  rw [if_neg h66] at h ⊢
  by_cases h69 : (data.get! (bump1 st).pos).toNat = 69
  · rw [if_pos h69] at h ⊢
    rw [rdvF_eq] at h
    split at h
    · exact absurd h (by simp)
    rename_i g p2 hrd
    try simp only [hrd]
    obtain ⟨hc, rfl⟩ := ite_some_iff h
    refine ⟨hzp p2, hcp p2, ?_⟩
    split
    · rw [fixL_setPos]
    · rename_i hn; exact absurd hc hn
  rw [if_neg h69] at h ⊢
  by_cases h90 : (data.get! (bump1 st).pos).toNat = 90
  · rw [if_pos h90] at h ⊢
    obtain ⟨hc, rfl⟩ := ite_some_iff h
    refine ⟨hzp _, hcp _, ?_⟩
    split
    · rw [fixL_setPos]
    · rename_i hn; exact absurd hc hn
  rw [if_neg h90] at h ⊢
  by_cases h87 : (data.get! (bump1 st).pos).toNat = 87
  · rw [if_pos h87] at h ⊢
    obtain ⟨hc, rfl⟩ := ite_some_iff h
    refine ⟨hzp _, hcp _, ?_⟩
    split
    · rw [fixL_setPos]
    · rename_i hn; exact absurd hc hn
  rw [if_neg h87] at h ⊢
  by_cases h75 : (data.get! (bump1 st).pos).toNat = 75
  · rw [if_pos h75] at h ⊢
    rw [rdvF_eq] at h
    split at h
    · exact absurd h (by simp)
    rename_i d p2 hrd
    try simp only [hrd]
    obtain ⟨hc, rfl⟩ := ite_some_iff h
    refine ⟨hzp p2, hcp p2, ?_⟩
    split
    · rw [fixL_setPos]
    · rename_i hn; exact absurd hc hn
  rw [if_neg h75] at h ⊢
  by_cases h80 : (data.get! (bump1 st).pos).toNat = 80
  · rw [if_pos h80] at h ⊢
    rw [rdListF_eq] at h
    split at h
    · exact absurd h (by simp)
    rename_i ds p2 hrd
    try simp only [hrd]
    rw [nodupN_eq] at h
    by_cases hc : (decide ((W - (bump1 st).chosen.length) < ds.length) && decide ds.Nodup &&
        ds.all (fun d => decide (d < (ofCols E).m) && (bump1 st).synd.get! d == 1)) = true
    swap
    · rw [if_neg hc] at h; exact absurd h (by simp)
    rw [if_pos hc] at h
    split
    swap
    · rename_i hn; exact absurd hc hn
    obtain ⟨hpk, rfl⟩ := ite_some_iff h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨-, hnd⟩, hall⟩ := hc
    have hds : ∀ d ∈ ds, d < E.m := fun d hd => (hall d hd).1
    refine ⟨hzp p2, hcp p2, ?_⟩
    rw [fixL_setPos]
    exact packP_pack1 E hwf ds _ (hzp p2) hnd hds hpk
  rw [if_neg h80] at h ⊢
  by_cases h83 : (data.get! (bump1 st).pos).toNat = 83
  · rw [if_pos h83] at h ⊢
    rw [rdListF_eq] at h
    split at h
    · exact absurd h (by simp)
    rename_i ds p2 hrd
    try simp only [hrd]
    rw [rdvF_eq] at h
    split at h
    · exact absurd h (by simp)
    rename_i ns p3 hrd3
    try simp only [hrd3]
    rw [rdPairsAcc_nil] at h
    split at h
    · exact absurd h (by simp)
    rename_i steps p4 hrd4
    try simp only [hrd4]
    rw [rdvF_eq] at h
    split at h
    · exact absurd h (by simp)
    rename_i td p5 hrd5
    try simp only [hrd5]
    rw [nodupN_eq] at h
    by_cases hc : (decide (ds.length = W - (bump1 st).chosen.length) && decide (0 < ds.length) && decide ds.Nodup &&
        ds.all (fun d => decide (d < (ofCols E).m) && (bump1 st).synd.get! d == 1) &&
        wipeB (mkPre (ofCols E)) (ofCols E) (bump1 st) ds steps td) = true
    swap
    · rw [if_neg hc] at h; exact absurd h (by simp)
    rw [if_pos hc] at h
    obtain ⟨hpk, rfl⟩ := ite_some_iff h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, hnd⟩, hall⟩, hw'⟩ := hc
    have hds : ∀ d ∈ ds, d < E.m := fun d hd => (hall d hd).1
    have hwx := wipeB_sound (ofCols E) (bump1 st) ds steps td hds hw'
    have hwx' : wipeX (ofCols E) (incOf (ofCols E)) (fixL (ofCols E) b0 w0 (bump1 st)) ds steps td = true := hwx
    have hc' : (decide (ds.length = W - (bump1 st).chosen.length) && decide (0 < ds.length) && decide ds.Nodup &&
        ds.all (fun d => decide (d < (ofCols E).m) && (bump1 st).synd.get! d == 1) &&
        wipeX (ofCols E) (incOf (ofCols E)) (fixL (ofCols E) b0 w0 (bump1 st)) ds steps td) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨⟨⟨⟨h1, h2⟩, hnd⟩, hall⟩, hwx'⟩
    split
    swap
    · rename_i hn; exact absurd hc' hn
    refine ⟨hzp p5, hcp p5, ?_⟩
    rw [fixL_setPos]
    exact packP_pack1 E hwf ds _ (hzp p5) hnd hds hpk
  rw [if_neg h83] at h ⊢
  by_cases h88 : (data.get! (bump1 st).pos).toNat = 88
  · rw [if_pos h88] at h ⊢
    obtain ⟨hc, rfl⟩ := ite_some_iff h
    refine ⟨hzp ((bump1 st).pos + 1), hcp ((bump1 st).pos + 1), ?_⟩
    split
    · rfl
    · rename_i hn; exact absurd hc hn
  rw [if_neg h88] at h
  exact absurd h (by simp)
termination_by (fuel, 0)

theorem kids1q_ref (hwf : E.WF) (fuel : Nat) (cs : List Nat) (st st' : St1) (hz : st.seen = ZS E)
    (hw : w0 ≤ st.chosen.length)
    (h : ExecQF.kids1q (mkPre (ofCols E)) (ofCols E) W G list data cutsOK grp mem b0 w0 fuel cs st = some st') :
    st'.seen = ZS E ∧ st'.chosen = st.chosen ∧
      Exec.kids1q (ofCols E) (incOf (ofCols E)) W G list data cutsOK grp mem fuel cs (fixL (ofCols E) b0 w0 st) =
        some (fixL (ofCols E) b0 w0 st') := by
  cases cs with
  | nil =>
    rw [ExecQF.kids1q] at h
    obtain rfl := (Option.some.inj h).symm
    exact ⟨hz, rfl, by rw [Exec.kids1q]⟩
  | cons c cs =>
    rw [ExecQF.kids1q] at h
    rw [Exec.kids1q]
    simp only [fixL_avail]
    set others := (mem.getD (grp.getD c 0) []).filter (fun c' => c' != c && st.avail.get! c' == 1) with hoth
    cases hn : ExecQF.node1q (mkPre (ofCols E)) (ofCols E) W G list data cutsOK grp mem b0 w0 fuel
        (hideCols others (selL (ofCols E) c st)) with
    | none => simp only [hn] at h; exact absurd h (by simp)
    | some st2 =>
    simp only [hn] at h
    have hzs : (hideCols others (selL (ofCols E) c st)).seen = ZS E := by rw [hide_seen, selL_seen]; exact hz
    have hcs : (hideCols others (selL (ofCols E) c st)).chosen = c :: st.chosen := by rw [hide_chosen, selL_chosen]
    obtain ⟨hz2, hc2, hn'⟩ := node1q_ref hwf fuel _ st2 hzs (by rw [hcs, List.length_cons]; omega) hn
    rw [fixL_sel (ofCols E) b0 w0 c st hw, fixL_hide, hn']
    dsimp only
    rw [fixL_restore,
      fixL_desel (ofCols E) b0 w0 c (restore1 others st2) st.chosen (by rw [restore_chosen, hc2, hcs]) hw]
    have hzd : (deselL (ofCols E) c (restore1 others st2)).seen = ZS E := by rw [deselL_seen, restore1_seen]; exact hz2
    have hcd : (deselL (ofCols E) c (restore1 others st2)).chosen = st.chosen := by
      rw [deselL_chosen, restore_chosen, hc2, hcs]; rfl
    obtain ⟨hz3, hc3, hk'⟩ := kids1q_ref hwf fuel cs _ st' hzd (by rw [hcd]; exact hw) h
    exact ⟨hz3, by rw [hc3, hcd], hk'⟩
termination_by (fuel, cs.length + 1)
end
end

end CDCert.Code.ExecQF

namespace CDCert.Code.ExecQF
open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF CDCert.Code.Exec

lemma fixL_start (M : Mx) (st : St1) : fixL M st.logm st.chosen.length st = st := by
  simp [fixL, logmOf]

theorem stmt_fastTaskQ : Stmt_fastTaskQ := by
  intro E W G list data grp mem s fuel hwf h
  unfold ExecQF.task1q at h
  unfold Exec.task1q
  split at h
  · exact absurd h (by simp)
  rename_i st hn
  set st0 : St1 := ⟨s.avail, s.synd, ByteArray.mk (Array.replicate (ofCols E).n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩
  obtain ⟨-, -, hn'⟩ := node1q_ref E W G list data false grp mem s.logm s.chosen.length hwf fuel st0 st rfl le_rfl hn
  have h0 : fixL (ofCols E) s.logm s.chosen.length st0 = st0 := fixL_start (ofCols E) st0
  rw [h0] at hn'
  rw [hn']; exact h

theorem stmt_fastPrepassQ : Stmt_fastPrepassQ := by
  intro E W G list data grp mem keys r fuel st hwf h
  unfold ExecQF.prepass1q at h
  unfold Exec.prepass1q
  set st0 := rootSt1q (ofCols E) grp keys r
  cases hn : ExecQF.node1q (mkPre (ofCols E)) (ofCols E) W G list data true grp mem st0.logm st0.chosen.length fuel st0 with
  | none => simp only [hn] at h; exact absurd h (by simp)
  | some st1 =>
  simp only [hn] at h
  have hz : st0.seen = ZS E := rfl
  obtain ⟨-, -, hn'⟩ := node1q_ref E W G list data true grp mem st0.logm st0.chosen.length hwf fuel st0 st1 hz le_rfl hn
  rw [fixL_start] at hn'
  rw [hn']
  obtain ⟨hp, rfl⟩ := ite_some_iff h
  exact ⟨fixL (ofCols E) st0.logm st0.chosen.length st1, by simp only [fixL_pos]; rw [if_pos hp], rfl, rfl⟩

end CDCert.Code.ExecQF
