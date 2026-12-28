/- Stmt_fastTask : an accepted fast L1 task is an accepted frozen `Exec.task1`. -/
import TwoLevel.FastWipe
import TwoLevel.ExecFastSpec

namespace CDCert.TwoLevel.ExecF
open CDCert CDCert.Fast CDCert.TwoLevel.Exec

lemma ite_some_iff {α : Type} {c : Prop} [Decidable c] {a b : α} (h : (if c then some a else none) = some b) :
    c ∧ a = b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact ⟨hc, Option.some.inj h⟩
  · rw [if_neg hc] at h; exact absurd h (by simp)

lemma restore1_seen : ∀ (cs : List Nat) (st : St1), (restore1 cs st).seen = st.seen := by
  intro cs; induction cs with
  | nil => intro st; rfl
  | cons c cs ih => intro st; rw [restore1, ih]

section
variable (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)
  (cutsOK : Bool)

/-- The scratch array of a task state. -/
def ZS : ByteArray := ByteArray.mk (Array.replicate E.n 0)

mutual
theorem node1_ref (hwf : E.WF) (fuel : Nat) (st st' : St1) (hz : st.seen = ZS E)
    (h : ExecF.node1 (mkPre (ofCols E)) (ofCols E) W G list data cutsOK fuel st = some st') :
    st'.seen = ZS E ∧ Exec.node1 (ofCols E) (incOf (ofCols E)) W G list data cutsOK fuel st = some st' := by
  rw [ExecF.node1] at h
  rw [Exec.node1]
  have hzb : (bump1 st).seen = ZS E := hz
  have hzp : ∀ p, (setPos1 p (bump1 st)).seen = ZS E := fun _ => hz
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
    cases hk : ExecF.kids1 (mkPre (ofCols E)) (ofCols E) W G list data cutsOK f
        (List.filter (fun c => (bump1 st).avail.get! c == 1) ((ofCols E).touch.getD d [])) (setPos1 p2 (bump1 st)) with
    | none => simp only [hk] at h; exact absurd h (by simp)
    | some st2 =>
    simp only [hk] at h
    obtain ⟨hz2, hk'⟩ := kids1_ref hwf f _ (setPos1 p2 (bump1 st)) st2 (hzp p2) hk
    simp only [hk']
    obtain rfl := (Option.some.inj h).symm
    exact ⟨by rw [restore1_seen]; exact hz2, rfl⟩
  rw [if_neg h66] at h ⊢
  by_cases h69 : (data.get! (bump1 st).pos).toNat = 69
  · rw [if_pos h69] at h ⊢
    rw [rdvF_eq] at h
    split at h
    · exact absurd h (by simp)
    rename_i g p2 hrd
    try simp only [hrd]
    obtain ⟨hc, rfl⟩ := ite_some_iff h
    exact ⟨hzp p2, by rw [if_pos hc]⟩
  rw [if_neg h69] at h ⊢
  by_cases h90 : (data.get! (bump1 st).pos).toNat = 90
  · rw [if_pos h90] at h ⊢
    obtain ⟨hc, rfl⟩ := ite_some_iff h
    exact ⟨hzp _, by rw [if_pos hc]⟩
  rw [if_neg h90] at h ⊢
  by_cases h87 : (data.get! (bump1 st).pos).toNat = 87
  · rw [if_pos h87] at h ⊢
    obtain ⟨hc, rfl⟩ := ite_some_iff h
    exact ⟨hzp _, by rw [if_pos hc]⟩
  rw [if_neg h87] at h ⊢
  by_cases h75 : (data.get! (bump1 st).pos).toNat = 75
  · rw [if_pos h75] at h ⊢
    rw [rdvF_eq] at h
    split at h
    · exact absurd h (by simp)
    rename_i d p2 hrd
    try simp only [hrd]
    obtain ⟨hc, rfl⟩ := ite_some_iff h
    exact ⟨hzp p2, by rw [if_pos hc]⟩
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
    rw [if_pos hc] at h ⊢
    obtain ⟨hpk, rfl⟩ := ite_some_iff h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨-, hnd⟩, hall⟩ := hc
    have hds : ∀ d ∈ ds, d < E.m := fun d hd => (hall d hd).1
    exact ⟨hzp p2, packP_pack1 E hwf ds _ (hzp p2) hnd hds hpk⟩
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
    obtain ⟨⟨⟨⟨h1, h2⟩, hnd⟩, hall⟩, hw⟩ := hc
    have hds : ∀ d ∈ ds, d < E.m := fun d hd => (hall d hd).1
    have hwx := wipeB_sound (ofCols E) (bump1 st) ds steps td hds hw
    have hc' : (decide (ds.length = W - (bump1 st).chosen.length) && decide (0 < ds.length) && decide ds.Nodup &&
        ds.all (fun d => decide (d < (ofCols E).m) && (bump1 st).synd.get! d == 1) &&
        wipeX (ofCols E) (incOf (ofCols E)) (bump1 st) ds steps td) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨⟨⟨⟨h1, h2⟩, hnd⟩, hall⟩, hwx⟩
    rw [if_pos hc']
    exact ⟨hzp p5, packP_pack1 E hwf ds _ (hzp p5) hnd hds hpk⟩
  rw [if_neg h83] at h ⊢
  by_cases h88 : (data.get! (bump1 st).pos).toNat = 88
  · rw [if_pos h88] at h ⊢
    obtain ⟨hc, rfl⟩ := ite_some_iff h
    exact ⟨hzp ((bump1 st).pos + 1), by rw [if_pos hc]⟩
  rw [if_neg h88] at h
  exact absurd h (by simp)
termination_by (fuel, 0)

theorem kids1_ref (hwf : E.WF) (fuel : Nat) (cs : List Nat) (st st' : St1) (hz : st.seen = ZS E)
    (h : ExecF.kids1 (mkPre (ofCols E)) (ofCols E) W G list data cutsOK fuel cs st = some st') :
    st'.seen = ZS E ∧ Exec.kids1 (ofCols E) (incOf (ofCols E)) W G list data cutsOK fuel cs st = some st' := by
  cases cs with
  | nil =>
    rw [ExecF.kids1] at h
    obtain rfl := (Option.some.inj h).symm
    exact ⟨hz, by rw [Exec.kids1]⟩
  | cons c cs =>
    rw [ExecF.kids1] at h
    rw [Exec.kids1]
    split at h
    · exact absurd h (by simp)
    rename_i st2 hn
    obtain ⟨hz2, hn'⟩ := node1_ref hwf fuel (sel1 (ofCols E) c st) st2 hz hn
    simp only [hn']
    exact kids1_ref hwf fuel cs (desel1 (ofCols E) c st2) st' hz2 h
termination_by (fuel, cs.length + 1)
end

end

theorem stmt_fastTask : Stmt_fastTask := by
  intro E W G list data s fuel hwf h
  unfold ExecF.task1 at h
  unfold Exec.task1
  split at h
  · exact absurd h (by simp)
  rename_i st hn
  obtain ⟨-, hn'⟩ := node1_ref E W G list data false hwf fuel _ st rfl hn
  rw [hn']; exact h

end CDCert.TwoLevel.ExecF
