/-
Code/ExecQSProof.lean — proof of QS1 (`Stmt_streamTaskQ`) from QS0.
-/
import Code.ExecQSSpec

namespace CDCert
namespace Code
namespace Exec
open CDCert.TwoLevel.Exec CDCert.Fast

section Proof
variable (M : Mx) (inc : ByteArray) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat))
  (cutsOK : Bool) (grp : Array Nat) (mem : Array (List Nat)) (P : QPre)

/-- The result of one node step as an `Option` continuation of the frozen recursion. -/
def nsRes (D : ByteArray) : NStep → Option St1
  | .fail => none
  | .more => none
  | .leaf st => some st
  | .branch f ch st => (kids1qq M inc W G list D cutsOK grp mem P f ch st).map (restore1 ch)

/-- L_body: the frozen `node1qq` is one `nodeStepS` on the same array followed by the recursion. -/
theorem node1qq_eq_step (D : ByteArray) (fuel : Nat) (st : St1) :
    node1qq M inc W G list D cutsOK grp mem P fuel st =
      nsRes M inc W G list cutsOK grp mem P D (nodeStepS M inc W G list cutsOK P D fuel st) := by
  rw [node1qq]
  unfold nodeStepS
  by_cases hp : (bump1 st).pos < D.size
  · simp only [hp, if_true]
    generalize ht : (D.get! (bump1 st).pos).toNat = t
    by_cases h66 : t = 66
    · subst h66
      simp only [if_true]
      rcases h : rdv D ((bump1 st).pos + 1) with _ | ⟨d, p2⟩
      · simp [nsRes]
      · simp only []
        by_cases hc : (decide (d < M.m) && (bump1 st).synd.get! d == 1) = true
        · simp only [hc, if_true]
          rcases fuel with _ | f
          · simp [nsRes]
          · simp only [nsRes]
            cases kids1qq M inc W G list D cutsOK grp mem P f _ _ <;> rfl
        · simp [hc, nsRes]
    simp only [h66, if_false]
    by_cases h69 : t = 69
    · subst h69
      simp only [if_true]
      rcases h : rdv D ((bump1 st).pos + 1) with _ | ⟨g, p2⟩
      · simp [nsRes]
      · simp only []
        split <;> simp [nsRes]
    simp only [h69, if_false]
    by_cases h90 : t = 90
    · subst h90; simp only [if_true]; split <;> simp [nsRes]
    simp only [h90, if_false]
    by_cases h87 : t = 87
    · subst h87; simp only [if_true]; split <;> simp [nsRes]
    simp only [h87, if_false]
    by_cases h75 : t = 75
    · subst h75
      simp only [if_true]
      rcases h : rdv D ((bump1 st).pos + 1) with _ | ⟨d, p2⟩
      · simp [nsRes]
      · simp only []
        split <;> simp [nsRes]
    simp only [h75, if_false]
    by_cases h80 : t = 80
    · subst h80
      simp only [if_true]
      rcases h : rdList D ((bump1 st).pos + 1) with _ | ⟨ds, p2⟩
      · simp [nsRes]
      · simp only []
        split
        · cases pack1 M ds (setPos1 p2 (bump1 st)) <;> simp [nsRes]
        · simp [nsRes]
    simp only [h80, if_false]
    by_cases h83 : t = 83
    · subst h83
      simp only [if_true]
      rcases h1 : rdList D ((bump1 st).pos + 1) with _ | ⟨ds, p2⟩
      · simp [nsRes]
      simp only []
      rcases h2 : rdv D p2 with _ | ⟨ns, p3⟩
      · simp [nsRes]
      simp only []
      rcases h3 : rdPairs D ns p3 with _ | ⟨steps, p4⟩
      · simp [nsRes]
      simp only []
      rcases h4 : rdv D p4 with _ | ⟨td, p5⟩
      · simp [nsRes]
      simp only []
      split
      · cases pack1 M ds (setPos1 p5 (bump1 st)) <;> simp [nsRes]
      · simp [nsRes]
    simp only [h83, if_false]
    by_cases h81 : t = 81
    · subst h81
      simp only [if_true]
      rcases h1 : rdList D ((bump1 st).pos + 1) with _ | ⟨ds, p2⟩
      · simp [nsRes]
      simp only []
      rcases h2 : rdv D p2 with _ | ⟨k, p3⟩
      · simp [nsRes]
      simp only []
      rcases h3 : rdPairs D k p3 with _ | ⟨hint, p4⟩
      · simp [nsRes]
      simp only []
      split
      · cases pack1 M ds (setPos1 p4 (bump1 st)) <;> simp [nsRes]
      · simp [nsRes]
    simp only [h81, if_false]
    by_cases h88 : t = 88
    · subst h88; simp only [if_true]; split <;> simp [nsRes]
    simp [h88, nsRes]
  · simp only [hp, if_false, nsRes]


/-- The state a leaf / branch step continues with. -/
def NStep.st? : NStep → Option St1
  | .leaf st => some st
  | .branch _ _ st => some st
  | _ => none

theorem pack1_pos {ds : List Nat} {st st' : St1} (h : pack1 M ds st = some st') : st'.pos = st.pos := by
  unfold pack1 at h
  split at h
  · simp at h
  · simp at h; subst h; rfl

/-- Positions: a leaf / branch step moves strictly forward and stays inside the array. -/
theorem step_pos (hQa : Stmt_rdvLocal) (hQb : Stmt_rdListLocal) (hQc : Stmt_rdPairsLocal)
    (buf : ByteArray) (fuel : Nat) (st st' : St1)
    (hs : (nodeStepS M inc W G list cutsOK P buf fuel st).st? = some st') :
    st.pos < st'.pos ∧ st'.pos ≤ buf.size := by
  unfold nodeStepS at hs
  dsimp only at hs
  have hb : (bump1 st).pos = st.pos := rfl
  by_cases hp : (bump1 st).pos < buf.size
  case neg => simp [hp, NStep.st?] at hs
  simp only [hp, if_true] at hs
  generalize ht : (buf.get! (bump1 st).pos).toNat = t at hs
  have hsp : ∀ p, (setPos1 p (bump1 st)).pos = p := fun _ => rfl
  by_cases h66 : t = 66
  · subst h66
    simp only [if_true] at hs
    rcases h : rdv buf ((bump1 st).pos + 1) with _ | ⟨d, p2⟩
    · simp [h, NStep.st?] at hs
    simp only [h] at hs
    obtain ⟨h1, h2, -⟩ := hQa _ _ _ _ h
    split at hs
    · rcases fuel with _ | f
      · simp [NStep.st?] at hs
      · simp [NStep.st?] at hs; subst hs; simp only [hsp]; omega
    · simp [NStep.st?] at hs
  simp only [h66, if_false] at hs
  by_cases h69 : t = 69
  · subst h69
    simp only [if_true] at hs
    rcases h : rdv buf ((bump1 st).pos + 1) with _ | ⟨g, p2⟩
    · simp [h, NStep.st?] at hs
    simp only [h] at hs
    obtain ⟨h1, h2, -⟩ := hQa _ _ _ _ h
    split at hs
    · simp [NStep.st?] at hs; subst hs; simp only [hsp]; omega
    · simp [NStep.st?] at hs
  simp only [h69, if_false] at hs
  by_cases h90 : t = 90
  · subst h90; simp only [if_true] at hs
    split at hs
    · simp [NStep.st?] at hs; subst hs; simp only [hsp]; omega
    · simp [NStep.st?] at hs
  simp only [h90, if_false] at hs
  by_cases h87 : t = 87
  · subst h87; simp only [if_true] at hs
    split at hs
    · simp [NStep.st?] at hs; subst hs; simp only [hsp]; omega
    · simp [NStep.st?] at hs
  simp only [h87, if_false] at hs
  by_cases h75 : t = 75
  · subst h75
    simp only [if_true] at hs
    rcases h : rdv buf ((bump1 st).pos + 1) with _ | ⟨d, p2⟩
    · simp [h, NStep.st?] at hs
    simp only [h] at hs
    obtain ⟨h1, h2, -⟩ := hQa _ _ _ _ h
    split at hs
    · simp [NStep.st?] at hs; subst hs; simp only [hsp]; omega
    · simp [NStep.st?] at hs
  simp only [h75, if_false] at hs
  by_cases h80 : t = 80
  · subst h80
    simp only [if_true] at hs
    rcases h : rdList buf ((bump1 st).pos + 1) with _ | ⟨ds, p2⟩
    · simp [h, NStep.st?] at hs
    simp only [h] at hs
    obtain ⟨h1, h2, -⟩ := hQb _ _ _ _ h
    split at hs
    · rcases hk : pack1 M ds (setPos1 p2 (bump1 st)) with _ | st''
      · simp [hk, NStep.st?] at hs
      · simp [hk, NStep.st?] at hs; subst hs
        rw [pack1_pos M hk, hsp]; omega
    · simp [NStep.st?] at hs
  simp only [h80, if_false] at hs
  by_cases h83 : t = 83
  · subst h83
    simp only [if_true] at hs
    rcases ha : rdList buf ((bump1 st).pos + 1) with _ | ⟨ds, p2⟩
    · simp [ha, NStep.st?] at hs
    simp only [ha] at hs
    obtain ⟨a1, a2, -⟩ := hQb _ _ _ _ ha
    rcases hb2 : rdv buf p2 with _ | ⟨ns, p3⟩
    · simp [hb2, NStep.st?] at hs
    simp only [hb2] at hs
    obtain ⟨b1, b2, -⟩ := hQa _ _ _ _ hb2
    rcases hc : rdPairs buf ns p3 with _ | ⟨steps, p4⟩
    · simp [hc, NStep.st?] at hs
    simp only [hc] at hs
    obtain ⟨c1, c2, -⟩ := hQc _ _ _ _ _ b2 hc
    rcases hd : rdv buf p4 with _ | ⟨td, p5⟩
    · simp [hd, NStep.st?] at hs
    simp only [hd] at hs
    obtain ⟨d1, d2, -⟩ := hQa _ _ _ _ hd
    split at hs
    · rcases hk : pack1 M ds (setPos1 p5 (bump1 st)) with _ | st''
      · simp [hk, NStep.st?] at hs
      · simp [hk, NStep.st?] at hs; subst hs
        rw [pack1_pos M hk, hsp]; omega
    · simp [NStep.st?] at hs
  simp only [h83, if_false] at hs
  by_cases h81 : t = 81
  · subst h81
    simp only [if_true] at hs
    rcases ha : rdList buf ((bump1 st).pos + 1) with _ | ⟨ds, p2⟩
    · simp [ha, NStep.st?] at hs
    simp only [ha] at hs
    obtain ⟨a1, a2, -⟩ := hQb _ _ _ _ ha
    rcases hb2 : rdv buf p2 with _ | ⟨k, p3⟩
    · simp [hb2, NStep.st?] at hs
    simp only [hb2] at hs
    obtain ⟨b1, b2, -⟩ := hQa _ _ _ _ hb2
    rcases hc : rdPairs buf k p3 with _ | ⟨hint, p4⟩
    · simp [hc, NStep.st?] at hs
    simp only [hc] at hs
    obtain ⟨c1, c2, -⟩ := hQc _ _ _ _ _ b2 hc
    split at hs
    · rcases hk : pack1 M ds (setPos1 p4 (bump1 st)) with _ | st''
      · simp [hk, NStep.st?] at hs
      · simp [hk, NStep.st?] at hs; subst hs
        rw [pack1_pos M hk, hsp]; omega
    · simp [NStep.st?] at hs
  simp only [h81, if_false] at hs
  by_cases h88 : t = 88
  · subst h88; simp only [if_true] at hs
    split at hs
    · simp [NStep.st?] at hs; subst hs; simp only [hsp]; omega
    · simp [NStep.st?] at hs
  simp [h88, NStep.st?] at hs


/-- A state with its position shifted by k (window position → absolute position). -/
def shiftSt (k : Nat) (st : St1) : St1 := { st with pos := k + st.pos }

@[simp] theorem shiftSt_avail (k : Nat) (st : St1) : (shiftSt k st).avail = st.avail := rfl
@[simp] theorem shiftSt_synd (k : Nat) (st : St1) : (shiftSt k st).synd = st.synd := rfl
@[simp] theorem shiftSt_seen (k : Nat) (st : St1) : (shiftSt k st).seen = st.seen := rfl
@[simp] theorem shiftSt_odd (k : Nat) (st : St1) : (shiftSt k st).odd = st.odd := rfl
@[simp] theorem shiftSt_logm (k : Nat) (st : St1) : (shiftSt k st).logm = st.logm := rfl
@[simp] theorem shiftSt_chosen (k : Nat) (st : St1) : (shiftSt k st).chosen = st.chosen := rfl
@[simp] theorem shiftSt_cuts (k : Nat) (st : St1) : (shiftSt k st).cuts = st.cuts := rfl
@[simp] theorem shiftSt_pos (k : Nat) (st : St1) : (shiftSt k st).pos = k + st.pos := rfl

/-- `D` holds, at offset k, the bytes of `buf` at positions [lo, hi) (those inside `buf`). -/
theorem wipeX_shift (k : Nat) (st : St1) (ds : List Nat) (steps : List (Nat × Nat)) (td : Nat) :
    wipeX M inc (shiftSt k st) ds steps td = wipeX M inc st ds steps td := rfl

def WinOn (D : ByteArray) (k : Nat) (buf : ByteArray) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → i < buf.size → k + i < D.size ∧ D.get! (k + i) = buf.get! i

def NStep.shift (k : Nat) : NStep → NStep
  | .leaf st => .leaf (shiftSt k st)
  | .branch f ch st => .branch f ch (shiftSt k st)
  | x => x

theorem sameBytes_of_winOn {D buf : ByteArray} {k lo hi p q : Nat} (hw : WinOn D k buf lo hi)
    (hlo : lo ≤ p) (hhi : q ≤ hi) (hq : q ≤ buf.size) : SameBytes buf p q D (k + p) := by
  intro j hj
  have := hw (p + j) (by omega) (by omega) (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.add_assoc]; exact this.1
  · rw [Nat.add_assoc]; exact this.2

theorem rdv_tr (hQa : Stmt_rdvLocal) {D buf : ByteArray} {k lo hi p v q : Nat} (hw : WinOn D k buf lo hi)
    (h : rdv buf p = some (v, q)) (hlo : lo ≤ p) (hhi : q ≤ hi) : rdv D (k + p) = some (v, k + q) := by
  obtain ⟨h1, h2, h3⟩ := hQa _ _ _ _ h
  have := h3 D (k + p) (sameBytes_of_winOn hw hlo hhi h2)
  rw [this]; congr 2; omega

theorem rdList_tr (hQb : Stmt_rdListLocal) {D buf : ByteArray} {k lo hi p q : Nat} {v : List Nat}
    (hw : WinOn D k buf lo hi) (h : rdList buf p = some (v, q)) (hlo : lo ≤ p) (hhi : q ≤ hi) :
    rdList D (k + p) = some (v, k + q) := by
  obtain ⟨h1, h2, h3⟩ := hQb _ _ _ _ h
  have := h3 D (k + p) (sameBytes_of_winOn hw hlo hhi h2)
  rw [this]; congr 2; omega

theorem rdPairs_tr (hQc : Stmt_rdPairsLocal) {D buf : ByteArray} {k lo hi n p q : Nat} {v : List (Nat × Nat)}
    (hw : WinOn D k buf lo hi) (hp : p ≤ buf.size) (h : rdPairs buf n p = some (v, q)) (hlo : lo ≤ p)
    (hhi : q ≤ hi) : rdPairs D n (k + p) = some (v, k + q) := by
  obtain ⟨h1, h2, h3⟩ := hQc _ _ _ _ _ hp h
  have := h3 D (k + p) (sameBytes_of_winOn hw hlo hhi h2)
  rw [this]; congr 2; omega

theorem pack1_shift (k : Nat) (ds : List Nat) (st : St1) :
    pack1 M ds (shiftSt k st) = (pack1 M ds st).map (shiftSt k) := by
  unfold pack1 shiftSt
  split <;> rename_i h <;> simp_all <;> rfl


/-- Window → absolute: a leaf / branch step on the window is the same step on any array that holds the record's
bytes at offset k (its state shifted by k). -/
theorem step_shift (hQa : Stmt_rdvLocal) (hQb : Stmt_rdListLocal) (hQc : Stmt_rdPairsLocal)
    (buf D : ByteArray) (k fuel : Nat) (st st' : St1)
    (hs : (nodeStepS M inc W G list cutsOK P buf fuel st).st? = some st') (hw : WinOn D k buf st.pos st'.pos) :
    nodeStepS M inc W G list cutsOK P D fuel (shiftSt k st) =
      (nodeStepS M inc W G list cutsOK P buf fuel st).shift k := by
  obtain ⟨hlt, hle⟩ := step_pos M inc W G list cutsOK P hQa hQb hQc buf fuel st st' hs
  obtain ⟨hpD, htD⟩ := hw st.pos (Nat.le_refl _) hlt (by omega)
  have hbs : bump1 (shiftSt k st) = shiftSt k (bump1 st) := rfl
  have hsp : ∀ p, setPos1 (k + p) (shiftSt k (bump1 st)) = shiftSt k (setPos1 p (bump1 st)) := fun _ => rfl
  have hpos : (bump1 st).pos = st.pos := rfl
  unfold nodeStepS at hs ⊢
  dsimp only at hs ⊢
  rw [hbs]
  have hp : (bump1 st).pos < buf.size := by rw [hpos]; omega
  have hpD' : (shiftSt k (bump1 st)).pos < D.size := by show k + st.pos < D.size; exact hpD
  have htag : D.get! (shiftSt k (bump1 st)).pos = buf.get! (bump1 st).pos := htD
  simp only [hp, hpD', if_true, htag] at hs ⊢
  have e1 : (shiftSt k (bump1 st)).pos + 1 = k + ((bump1 st).pos + 1) := by show k + st.pos + 1 = _; omega
  generalize ht : (buf.get! (bump1 st).pos).toNat = t at hs ⊢
  by_cases h66 : t = 66
  · subst h66
    simp only [if_true] at hs ⊢
    rcases h : rdv buf ((bump1 st).pos + 1) with _ | ⟨d, p2⟩
    · simp [h, NStep.st?] at hs
    simp only [h] at hs ⊢
    split at hs
    · rename_i hc
      rcases fuel with _ | f
      · simp [NStep.st?] at hs
      simp only [NStep.st?, Option.some.injEq] at hs
      subst hs
      have hd := rdv_tr hQa hw h (by omega) (Nat.le_refl _)
      rw [e1, hd]
      simp only [shiftSt_synd, shiftSt_avail, hc, if_true, NStep.shift, hsp]
      all_goals (first | rfl | (rw [if_pos hc]) | simp_all)
    · simp [NStep.st?] at hs
  simp only [h66, if_false] at hs ⊢
  by_cases h69 : t = 69
  · subst h69
    simp only [if_true] at hs ⊢
    rcases h : rdv buf ((bump1 st).pos + 1) with _ | ⟨g, p2⟩
    · simp [h, NStep.st?] at hs
    simp only [h] at hs ⊢
    split at hs
    · rename_i hc
      simp only [NStep.st?, Option.some.injEq] at hs
      subst hs
      have hd := rdv_tr hQa hw h (by omega) (Nat.le_refl _)
      rw [e1, hd]
      simp only [shiftSt_odd, shiftSt_logm, shiftSt_chosen, hc, if_true, NStep.shift, hsp]
      all_goals (first | rfl | (rw [if_pos hc]) | simp_all)
    · simp [NStep.st?] at hs
  simp only [h69, if_false] at hs ⊢
  by_cases h90 : t = 90
  · subst h90
    simp only [if_true] at hs ⊢
    split at hs
    · rename_i hc
      simp only [shiftSt_odd, shiftSt_logm, hc, if_true, NStep.shift, e1, hsp]
      all_goals (first | rfl | (rw [if_pos hc]) | simp_all)
    · simp [NStep.st?] at hs
  simp only [h90, if_false] at hs ⊢
  by_cases h87 : t = 87
  · subst h87
    simp only [if_true] at hs ⊢
    split at hs
    · rename_i hc
      simp only [shiftSt_odd, shiftSt_chosen, hc, if_true, NStep.shift, e1, hsp]
      all_goals (first | rfl | (rw [if_pos hc]) | simp_all)
    · simp [NStep.st?] at hs
  simp only [h87, if_false] at hs ⊢
  by_cases h75 : t = 75
  · subst h75
    simp only [if_true] at hs ⊢
    rcases h : rdv buf ((bump1 st).pos + 1) with _ | ⟨d, p2⟩
    · simp [h, NStep.st?] at hs
    simp only [h] at hs ⊢
    split at hs
    · rename_i hc
      simp only [NStep.st?, Option.some.injEq] at hs
      subst hs
      have hd := rdv_tr hQa hw h (by omega) (Nat.le_refl _)
      rw [e1, hd]
      simp only [shiftSt_synd, shiftSt_avail, hc, if_true, NStep.shift, hsp]
      all_goals (first | rfl | (rw [if_pos hc]) | simp_all)
    · simp [NStep.st?] at hs
  simp only [h75, if_false] at hs ⊢
  by_cases h80 : t = 80
  · subst h80
    simp only [if_true] at hs ⊢
    rcases h : rdList buf ((bump1 st).pos + 1) with _ | ⟨ds, p2⟩
    · simp [h, NStep.st?] at hs
    simp only [h] at hs ⊢
    split at hs
    · rename_i hc
      rcases hk : pack1 M ds (setPos1 p2 (bump1 st)) with _ | st''
      · simp [hk, NStep.st?] at hs
      simp only [hk, NStep.st?, Option.some.injEq] at hs
      subst hs
      have hpk := pack1_pos M hk
      have hd := rdList_tr hQb hw h (by omega) (by rw [hpk]; exact Nat.le_refl _)
      rw [e1, hd]
      simp only [shiftSt_synd, shiftSt_chosen, hc, if_true, hsp, pack1_shift, hk, Option.map, NStep.shift]
      all_goals (first | rfl | (rw [if_pos hc]) | simp_all)
    · simp [NStep.st?] at hs
  simp only [h80, if_false] at hs ⊢
  by_cases h83 : t = 83
  · subst h83
    simp only [if_true] at hs ⊢
    rcases ha : rdList buf ((bump1 st).pos + 1) with _ | ⟨ds, p2⟩
    · simp [ha, NStep.st?] at hs
    simp only [ha] at hs ⊢
    obtain ⟨a1, a2, -⟩ := hQb _ _ _ _ ha
    rcases hb2 : rdv buf p2 with _ | ⟨ns, p3⟩
    · simp [hb2, NStep.st?] at hs
    simp only [hb2] at hs ⊢
    obtain ⟨b1, b2, -⟩ := hQa _ _ _ _ hb2
    rcases hc3 : rdPairs buf ns p3 with _ | ⟨steps, p4⟩
    · simp [hc3, NStep.st?] at hs
    simp only [hc3] at hs ⊢
    obtain ⟨c1, c2, -⟩ := hQc _ _ _ _ _ b2 hc3
    rcases hd4 : rdv buf p4 with _ | ⟨td, p5⟩
    · simp [hd4, NStep.st?] at hs
    simp only [hd4] at hs ⊢
    obtain ⟨d1, d2, -⟩ := hQa _ _ _ _ hd4
    split at hs
    · rename_i hc
      rcases hk : pack1 M ds (setPos1 p5 (bump1 st)) with _ | st''
      · simp [hk, NStep.st?] at hs
      simp only [hk, NStep.st?, Option.some.injEq] at hs
      subst hs
      have hpk := pack1_pos M hk
      have hpk' : (setPos1 p5 (bump1 st)).pos = p5 := rfl
      have ta := rdList_tr hQb hw ha (by omega) (by rw [hpk, hpk']; omega)
      have tb := rdv_tr hQa hw hb2 (by omega) (by rw [hpk, hpk']; omega)
      have tc := rdPairs_tr hQc hw b2 hc3 (by omega) (by rw [hpk, hpk']; omega)
      have td' := rdv_tr hQa hw hd4 (by omega) (by rw [hpk, hpk']; omega)
      rw [e1, ta]; simp only []
      rw [tb]; simp only []
      rw [tc]; simp only []
      rw [td']; simp only []
      simp only [shiftSt_synd, shiftSt_chosen, wipeX_shift, hsp, pack1_shift, hk, Option.map, NStep.shift]
      split
      · rfl
      · rename_i hn; exact absurd hc hn
    · simp [NStep.st?] at hs
  simp only [h83, if_false] at hs ⊢
  by_cases h81 : t = 81
  · subst h81
    simp only [if_true] at hs ⊢
    rcases ha : rdList buf ((bump1 st).pos + 1) with _ | ⟨ds, p2⟩
    · simp [ha, NStep.st?] at hs
    simp only [ha] at hs ⊢
    obtain ⟨a1, a2, -⟩ := hQb _ _ _ _ ha
    rcases hb2 : rdv buf p2 with _ | ⟨kk, p3⟩
    · simp [hb2, NStep.st?] at hs
    simp only [hb2] at hs ⊢
    obtain ⟨b1, b2, -⟩ := hQa _ _ _ _ hb2
    rcases hc3 : rdPairs buf kk p3 with _ | ⟨hint, p4⟩
    · simp [hc3, NStep.st?] at hs
    simp only [hc3] at hs ⊢
    obtain ⟨c1, c2, -⟩ := hQc _ _ _ _ _ b2 hc3
    split at hs
    · rename_i hc
      rcases hk : pack1 M ds (setPos1 p4 (bump1 st)) with _ | st''
      · simp [hk, NStep.st?] at hs
      simp only [hk, NStep.st?, Option.some.injEq] at hs
      subst hs
      have hpk := pack1_pos M hk
      have hpk' : (setPos1 p4 (bump1 st)).pos = p4 := rfl
      have ta := rdList_tr hQb hw ha (by omega) (by rw [hpk, hpk']; omega)
      have tb := rdv_tr hQa hw hb2 (by omega) (by rw [hpk, hpk']; omega)
      have tc := rdPairs_tr hQc hw b2 hc3 (by omega) (by rw [hpk, hpk']; omega)
      rw [e1, ta]; simp only []
      rw [tb]; simp only []
      rw [tc]; simp only []
      simp only [shiftSt_synd, shiftSt_avail, shiftSt_chosen, hc, if_true, hsp, pack1_shift, hk, Option.map,
        NStep.shift]
      all_goals (first | rfl | (rw [if_pos hc]) | simp_all)
    · simp [NStep.st?] at hs
  simp only [h81, if_false] at hs ⊢
  by_cases h88 : t = 88
  · subst h88
    simp only [if_true] at hs ⊢
    split at hs
    · rename_i hc
      simp only [hc, if_true, NStep.shift, e1]
      all_goals (first | rfl | (rw [if_pos hc]) | simp_all)
    · simp [NStep.st?] at hs
  simp [h88, NStep.st?] at hs



/-! ### Shift commutation for the state helpers -/

theorem shiftSt_zero (st : St1) : shiftSt 0 st = st := by cases st; simp [shiftSt]

theorem restore1_shift (k : Nat) : ∀ (ch : List Nat) (st : St1), restore1 ch (shiftSt k st) = shiftSt k (restore1 ch st)
  | [], _ => rfl
  | c :: cs, st => by simp only [restore1]; exact restore1_shift k cs { st with avail := st.avail.set! c 1 }

theorem hideCols_shift (k : Nat) : ∀ (ch : List Nat) (st : St1), hideCols ch (shiftSt k st) = shiftSt k (hideCols ch st)
  | [], _ => rfl
  | c :: cs, st => by simp only [hideCols]; exact hideCols_shift k cs { st with avail := st.avail.set! c 0 }

theorem sel1_shift (k c : Nat) (st : St1) : sel1 M c (shiftSt k st) = shiftSt k (sel1 M c st) := by
  cases st; rfl

theorem desel1_shift (k c : Nat) (st : St1) : desel1 M c (shiftSt k st) = shiftSt k (desel1 M c st) := by
  cases st; rfl

theorem restore1_pos : ∀ (ch : List Nat) (st : St1), (restore1 ch st).pos = st.pos
  | [], _ => rfl
  | c :: cs, st => by simp only [restore1]; exact restore1_pos cs _

theorem hideCols_pos : ∀ (ch : List Nat) (st : St1), (hideCols ch st).pos = st.pos
  | [], _ => rfl
  | c :: cs, st => by simp only [hideCols]; exact hideCols_pos cs _

theorem sel1_pos (c : Nat) (st : St1) : (sel1 M c st).pos = st.pos := by cases st; rfl
theorem desel1_pos (c : Nat) (st : St1) : (desel1 M c st).pos = st.pos := by cases st; rfl

/-! ### ByteArray helpers -/

theorem bget_of_lt {a : ByteArray} {i : Nat} (h : i < a.size) : a.get! i = a[i] := by
  cases a with
  | mk bs =>
    simp only [ByteArray.get!]
    have h' : i < bs.size := h
    rw [getElem!_pos bs i h']
    rfl

theorem bget_extract {a : ByteArray} {s e i : Nat} (h : i < (a.extract s e).size) :
    (a.extract s e).get! i = a.get! (s + i) := by
  rw [bget_of_lt h, bget_of_lt (ByteArray.getElem_extract_aux h), ByteArray.getElem_extract]

theorem bget_append_left {a b : ByteArray} {i : Nat} (h : i < a.size) : (a ++ b).get! i = a.get! i := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [bget_of_lt h', bget_of_lt h, ByteArray.getElem_append_left h]

theorem bget_append_right {a b : ByteArray} {i : Nat} (h1 : a.size ≤ i) (h2 : i < a.size + b.size) :
    (a ++ b).get! (i) = b.get! (i - a.size) := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  have h'' : i - a.size < b.size := by omega
  rw [bget_of_lt h', bget_of_lt h'', ByteArray.getElem_append_right h1]


/-! ### Denotation of a machine configuration on an absolute array D -/

/-- What the continuation stack does with a returned (absolute) state, in the frozen recursion on D. -/
def denK (D : ByteArray) : List KFrame → St1 → Option St1
  | [], st => some st
  | .node ch :: K, st => denK D K (restore1 ch st)
  | .kid fuel x others cs :: K, st =>
    (kids1qq M inc W G list D cutsOK grp mem P fuel cs (desel1 M x (restore1 others st))).bind (denK D K)

/-- The final result of the frozen recursion on D that a configuration (window offset k) stands for. -/
def denC (D : ByteArray) (k : Nat) : Ctl → List KFrame → Option St1
  | .node fuel st, K => (node1qq M inc W G list D cutsOK grp mem P fuel (shiftSt k st)).bind (denK M inc W G list cutsOK grp mem P D K)
  | .kids fuel cs st, K => (kids1qq M inc W G list D cutsOK grp mem P fuel cs (shiftSt k st)).bind (denK M inc W G list cutsOK grp mem P D K)
  | .ret st, K => denK M inc W G list cutsOK grp mem P D K (shiftSt k st)

/-- The state held by the control. -/
def ctlSt : Ctl → St1
  | .node _ st => st
  | .kids _ _ st => st
  | .ret st => st

/-- The invariant: the window is D at offset `dropped`; a running configuration stands for the answer A and its
position is inside the window; an accepted one has delivered A. -/
def InvS (D : ByteArray) (A : Option St1) (c : SCfg) : Prop :=
  WinOn D c.dropped c.buf 0 c.buf.size ∧
  (c.status = .running → denC M inc W G list cutsOK grp mem P D c.dropped c.ctl c.stack = A ∧ (ctlSt c.ctl).pos ≤ c.buf.size) ∧
  (c.status = .accepted → ∃ st, A = some st ∧ st.pos = c.consumed)

theorem kids1qq_nil (D : ByteArray) (fuel : Nat) (st : St1) :
    kids1qq M inc W G list D cutsOK grp mem P fuel [] st = some st := by
  rw [kids1qq]

theorem kids1qq_cons (D : ByteArray) (fuel x : Nat) (cs : List Nat) (st : St1) :
    kids1qq M inc W G list D cutsOK grp mem P fuel (x :: cs) st =
      (node1qq M inc W G list D cutsOK grp mem P fuel
          (hideCols ((mem.getD (grp.getD x 0) []).filter (fun c' => c' != x && st.avail.get! c' == 1)) (sel1 M x st))).bind
        (fun st' => kids1qq M inc W G list D cutsOK grp mem P fuel cs
          (desel1 M x (restore1 ((mem.getD (grp.getD x 0) []).filter (fun c' => c' != x && st.avail.get! c' == 1)) st'))) := by
  rw [kids1qq]
  cases node1qq M inc W G list D cutsOK grp mem P fuel _ <;> rfl

theorem winOn_mono {D buf : ByteArray} {k lo hi lo' hi' : Nat} (h : WinOn D k buf lo hi) (h1 : lo ≤ lo') (h2 : hi' ≤ hi) :
    WinOn D k buf lo' hi' := fun i a b c => h i (by omega) (by omega) c

theorem winOn_full {D buf : ByteArray} {k lo hi : Nat} (h : WinOn D k buf 0 buf.size) : WinOn D k buf lo hi :=
  fun i _ _ c => h i (Nat.zero_le _) c c

/-- runS preserves the invariant (and never touches the window). -/
theorem runS_inv (hQa : Stmt_rdvLocal) (hQb : Stmt_rdListLocal) (hQc : Stmt_rdPairsLocal) (D : ByteArray) (A : Option St1) :
    ∀ (b : Nat) (c : SCfg), InvS M inc W G list cutsOK grp mem P D A c →
      InvS M inc W G list cutsOK grp mem P D A (runS M inc W G list cutsOK grp mem P b c) ∧
      (runS M inc W G list cutsOK grp mem P b c).buf = c.buf ∧ (runS M inc W G list cutsOK grp mem P b c).dropped = c.dropped
  | 0, c, h => by
    unfold runS
    split
    · refine ⟨⟨h.1, fun hs => by simp at hs, fun hs => by simp at hs⟩, by first | rfl | trivial, by first | rfl | trivial⟩
    · exact ⟨h, by first | rfl | trivial, by first | rfl | trivial⟩
  | b + 1, c, h => by
    obtain ⟨hw, hrun, hacc⟩ := h
    unfold runS
    by_cases hst : c.status = .running
    case neg => rw [if_pos hst]; exact ⟨⟨hw, hrun, hacc⟩, by first | rfl | trivial, by first | rfl | trivial⟩
    rw [if_neg (fun h' => h' hst)]
    obtain ⟨hden, hpos⟩ := hrun hst
    rcases c with ⟨ctl, stack, buf, dropped, status, consumed⟩
    simp only at hst hden hpos hw hacc ⊢
    subst hst
    cases ctl with
    | node fuel st =>
      simp only [ctlSt] at hpos
      simp only []
      rcases hns : nodeStepS M inc W G list cutsOK P buf fuel st with _ | _ | st' | ⟨f, ch, st'⟩
      · exact ⟨⟨hw, fun h => by simp at h, fun h => by simp at h⟩, by first | rfl | trivial, by first | rfl | trivial⟩
      · exact ⟨⟨hw, fun _ => ⟨hden, hpos⟩, fun h => by simp at h⟩, by first | rfl | trivial, by first | rfl | trivial⟩
      · have hs : (nodeStepS M inc W G list cutsOK P buf fuel st).st? = some st' := by rw [hns]; rfl
        obtain ⟨hlt, hle⟩ := step_pos M inc W G list cutsOK P hQa hQb hQc buf fuel st st' hs
        have hsh := step_shift M inc W G list cutsOK P hQa hQb hQc buf D dropped fuel st st' hs (winOn_full hw)
        rw [hns] at hsh
        have hnode : node1qq M inc W G list D cutsOK grp mem P fuel (shiftSt dropped st) = some (shiftSt dropped st') := by
          rw [node1qq_eq_step, hsh]; rfl
        obtain ⟨i, hb, hd⟩ := runS_inv hQa hQb hQc D A b
          ⟨.ret st', stack, buf, dropped, .running, consumed⟩
          ⟨hw, fun _ => ⟨by simp only [denC] at hden ⊢; rw [hnode] at hden; exact hden, hle⟩, fun h => by simp at h⟩
        exact ⟨i, by first | exact hb | trivial, by first | exact hd | trivial⟩
      · have hs : (nodeStepS M inc W G list cutsOK P buf fuel st).st? = some st' := by rw [hns]; rfl
        obtain ⟨hlt, hle⟩ := step_pos M inc W G list cutsOK P hQa hQb hQc buf fuel st st' hs
        have hsh := step_shift M inc W G list cutsOK P hQa hQb hQc buf D dropped fuel st st' hs (winOn_full hw)
        rw [hns] at hsh
        have hnode : node1qq M inc W G list D cutsOK grp mem P fuel (shiftSt dropped st) =
            (kids1qq M inc W G list D cutsOK grp mem P f ch (shiftSt dropped st')).map (restore1 ch) := by
          rw [node1qq_eq_step, hsh]; rfl
        obtain ⟨i, hb, hd⟩ := runS_inv hQa hQb hQc D A b
          ⟨.kids f ch st', .node ch :: stack, buf, dropped, .running, consumed⟩
          ⟨hw, fun _ => ⟨by
            simp only [denC] at hden ⊢; rw [hnode] at hden; rw [← hden]
            cases kids1qq M inc W G list D cutsOK grp mem P f ch (shiftSt dropped st') <;> rfl, hle⟩,
            fun h => by simp at h⟩
        exact ⟨i, by first | exact hb | trivial, by first | exact hd | trivial⟩
    | kids fuel cs st =>
      simp only [ctlSt] at hpos
      cases cs with
      | nil =>
        simp only []
        obtain ⟨i, hb, hd⟩ := runS_inv hQa hQb hQc D A b
          ⟨.ret st, stack, buf, dropped, .running, consumed⟩
          ⟨hw, fun _ => ⟨by simp only [denC, kids1qq_nil] at hden ⊢; exact hden, hpos⟩, fun h => by simp at h⟩
        exact ⟨i, by first | exact hb | trivial, by first | exact hd | trivial⟩
      | cons x cs =>
        simp only []
        obtain ⟨i, hb, hd⟩ := runS_inv hQa hQb hQc D A b
          ⟨.node fuel (hideCols ((mem.getD (grp.getD x 0) []).filter (fun c' => c' != x && st.avail.get! c' == 1)) (sel1 M x st)),
           .kid fuel x ((mem.getD (grp.getD x 0) []).filter (fun c' => c' != x && st.avail.get! c' == 1)) cs :: stack,
           buf, dropped, .running, consumed⟩
          ⟨hw, fun _ => ⟨by
            simp only [denC, kids1qq_cons, shiftSt_avail, sel1_shift, hideCols_shift, Option.bind_assoc] at hden ⊢
            rw [← hden]; rfl, by simp only [ctlSt, hideCols_pos, sel1_pos]; exact hpos⟩, fun h => by simp at h⟩
        exact ⟨i, by first | exact hb | trivial, by first | exact hd | trivial⟩
    | ret st =>
      simp only [ctlSt] at hpos
      cases stack with
      | nil =>
        simp only []
        refine ⟨⟨hw, fun h => by simp at h, fun _ => ⟨shiftSt dropped st, ?_, rfl⟩⟩, by first | rfl | trivial, by first | rfl | trivial⟩
        simp only [denC, denK] at hden; exact hden.symm
      | cons fr stack =>
        cases fr with
        | node ch =>
          simp only []
          obtain ⟨i, hb, hd⟩ := runS_inv hQa hQb hQc D A b
            ⟨.ret (restore1 ch st), stack, buf, dropped, .running, consumed⟩
            ⟨hw, fun _ => ⟨by simp only [denC, denK, restore1_shift] at hden ⊢; exact hden,
              by simp only [ctlSt, restore1_pos]; exact hpos⟩, fun h => by simp at h⟩
          exact ⟨i, by first | exact hb | trivial, by first | exact hd | trivial⟩
        | kid fuel x others cs =>
          simp only []
          obtain ⟨i, hb, hd⟩ := runS_inv hQa hQb hQc D A b
            ⟨.kids fuel cs (desel1 M x (restore1 others st)), stack, buf, dropped, .running, consumed⟩
            ⟨hw, fun _ => ⟨by simp only [denC, denK, restore1_shift, desel1_shift] at hden ⊢; exact hden,
              by simp only [ctlSt, desel1_pos, restore1_pos]; exact hpos⟩, fun h => by simp at h⟩
          exact ⟨i, by first | exact hb | trivial, by first | exact hd | trivial⟩


/-! ### trim, feed, fold -/

theorem trimS_inv (D : ByteArray) (A : Option St1) (c : SCfg) (h : InvS M inc W G list cutsOK grp mem P D A c) :
    InvS M inc W G list cutsOK grp mem P D A (trimS c) ∧
    ((trimS c).status = c.status) ∧
    (c.status = .running → (trimS c).dropped + (trimS c).buf.size = c.dropped + c.buf.size) := by
  obtain ⟨hw, hrun, hacc⟩ := h
  rcases c with ⟨ctl, stack, buf, dropped, status, consumed⟩
  dsimp only at hw hrun hacc
  cases status with
  | running =>
    cases ctl with
    | node fuel st =>
      obtain ⟨hden, hpos⟩ := hrun rfl
      dsimp only [ctlSt] at hpos
      simp only [trimS]
      have hsz : (buf.extract st.pos buf.size).size = buf.size - st.pos := by
        rw [ByteArray.size_extract]; omega
      refine ⟨⟨?_, fun _ => ⟨?_, ?_⟩, fun h => by cases h⟩, by first | rfl | trivial, fun _ => ?_⟩
      · intro i _ _ hi
        dsimp only at hi ⊢
        rw [hsz] at hi
        obtain ⟨h1, h2⟩ := hw (st.pos + i) (Nat.zero_le _) (by omega) (by omega)
        refine ⟨by omega, ?_⟩
        rw [bget_extract (by rw [hsz]; exact hi)]
        have : dropped + st.pos + i = dropped + (st.pos + i) := by omega
        rw [this]; exact h2
      · try dsimp only
        simp only [denC] at hden ⊢
        have : shiftSt (dropped + st.pos) (setPos1 0 st) = shiftSt dropped st := by
          cases st; simp [shiftSt, setPos1]
        rw [this]; exact hden
      · try dsimp only
        simp [ctlSt, setPos1]
      · try dsimp only
        rw [hsz]; omega
    | kids _ _ _ => exact ⟨⟨hw, hrun, hacc⟩, rfl, fun _ => rfl⟩
    | ret _ => exact ⟨⟨hw, hrun, hacc⟩, rfl, fun _ => rfl⟩
  | accepted => exact ⟨⟨hw, hrun, hacc⟩, rfl, fun h => by cases h⟩
  | rejected => exact ⟨⟨hw, hrun, hacc⟩, rfl, fun h => by cases h⟩
  | stuck => exact ⟨⟨hw, hrun, hacc⟩, rfl, fun h => by cases h⟩

theorem feedS_inv (hQa : Stmt_rdvLocal) (hQb : Stmt_rdListLocal) (hQc : Stmt_rdPairsLocal)
    (D : ByteArray) (A : Option St1) (c : SCfg) (ch : ByteArray) (F : Nat)
    (h : InvS M inc W G list cutsOK grp mem P D A c) (hF : c.status = .running → c.dropped + c.buf.size = F)
    (hD : ∀ j, j < ch.size → F + j < D.size ∧ D.get! (F + j) = ch.get! j) :
    InvS M inc W G list cutsOK grp mem P D A (feedS M inc W G list cutsOK grp mem P c ch) ∧
    ((feedS M inc W G list cutsOK grp mem P c ch).status = .running →
      (feedS M inc W G list cutsOK grp mem P c ch).dropped + (feedS M inc W G list cutsOK grp mem P c ch).buf.size = F + ch.size) := by
  unfold feedS
  by_cases hst : c.status = .running
  case neg => rw [if_pos hst]; exact ⟨h, fun h' => absurd h' hst⟩
  rw [if_neg (fun h' => h' hst)]
  obtain ⟨hw, hrun, hacc⟩ := h
  obtain ⟨hden, hpos⟩ := hrun hst
  have hF' := hF hst
  have h1 : InvS M inc W G list cutsOK grp mem P D A { c with buf := c.buf ++ ch } := by
    refine ⟨?_, fun _ => ⟨hden, ?_⟩, fun h' => absurd h' (by simp [hst])⟩
    · intro i _ _ hi
      simp only [ByteArray.size_append] at hi
      by_cases hl : i < c.buf.size
      · obtain ⟨a1, a2⟩ := hw i (Nat.zero_le _) hl hl
        exact ⟨a1, by simp only []; rw [bget_append_left hl]; exact a2⟩
      · obtain ⟨a1, a2⟩ := hD (i - c.buf.size) (by omega)
        refine ⟨by simp only []; omega, ?_⟩
        simp only []
        rw [bget_append_right (by omega) (by omega)]
        have : c.dropped + i = F + (i - c.buf.size) := by omega
        rw [this]; exact a2
    · simp only [ByteArray.size_append]; omega
  obtain ⟨i2, hb2, hd2⟩ := runS_inv M inc W G list cutsOK grp mem P hQa hQb hQc D A _ _ h1
  obtain ⟨i3, hs3, hsum⟩ := trimS_inv M inc W G list cutsOK grp mem P D A _ i2
  refine ⟨i3, fun hr => ?_⟩
  rw [hs3] at hr
  rw [hsum hr, hb2, hd2]
  simp only [ByteArray.size_append]; omega

theorem concatB_foldl (a : ByteArray) : ∀ (l : List ByteArray), l.foldl (· ++ ·) a = a ++ l.foldl (· ++ ·) ByteArray.empty
  | [] => by simp [ByteArray.append_empty]
  | x :: l => by
    simp only [List.foldl_cons]
    rw [concatB_foldl (a ++ x) l, concatB_foldl (ByteArray.empty ++ x) l, ByteArray.empty_append, ByteArray.append_assoc]

theorem concatB_cons (x : ByteArray) (l : List ByteArray) : concatB (x :: l) = x ++ concatB l := by
  unfold concatB; simp only [List.foldl_cons]; rw [concatB_foldl, ByteArray.empty_append]

theorem fold_inv (hQa : Stmt_rdvLocal) (hQb : Stmt_rdListLocal) (hQc : Stmt_rdPairsLocal) (D : ByteArray) (A : Option St1) :
    ∀ (rest : List ByteArray) (c : SCfg) (F : Nat), InvS M inc W G list cutsOK grp mem P D A c →
      (c.status = .running → c.dropped + c.buf.size = F) →
      (∀ j, j < (concatB rest).size → F + j < D.size ∧ D.get! (F + j) = (concatB rest).get! j) →
      InvS M inc W G list cutsOK grp mem P D A (rest.foldl (feedS M inc W G list cutsOK grp mem P) c)
  | [], c, _, h, _, _ => h
  | x :: rest, c, F, h, hF, hD => by
    simp only [List.foldl_cons]
    rw [concatB_cons] at hD
    obtain ⟨h1, hF1⟩ := feedS_inv M inc W G list cutsOK grp mem P hQa hQb hQc D A c x F h hF
      (fun j hj => by
        obtain ⟨a1, a2⟩ := hD j (by rw [ByteArray.size_append]; omega)
        exact ⟨a1, by rw [a2, bget_append_left hj]⟩)
    refine fold_inv hQa hQb hQc D A rest _ (F + x.size) h1 hF1 (fun j hj => ?_)
    obtain ⟨a1, a2⟩ := hD (x.size + j) (by rw [ByteArray.size_append]; omega)
    have e : F + (x.size + j) = F + x.size + j := by omega
    rw [e] at a1 a2
    refine ⟨a1, ?_⟩
    rw [a2, bget_append_right (by omega) (by rw [ByteArray.size_append] at *; omega)]
    congr 1; omega


/-! ### Prefix locality of the frozen recursion, and QS1 -/

/-- Only a 'B' record branches, and only with fuel f + 1. -/
theorem step_branch_fuel (buf : ByteArray) (fuel f : Nat) (ch : List Nat) (st st' : St1)
    (h : nodeStepS M inc W G list cutsOK P buf fuel st = .branch f ch st') : fuel = f + 1 := by
  unfold nodeStepS at h
  dsimp only at h
  by_cases hp : (bump1 st).pos < buf.size
  case neg => simp [hp] at h
  simp only [hp, if_true] at h
  generalize ht : (buf.get! (bump1 st).pos).toNat = t at h
  by_cases h66 : t = 66
  · subst h66
    simp only [if_true] at h
    rcases hr : rdv buf ((bump1 st).pos + 1) with _ | ⟨d, p2⟩
    · simp [hr] at h
    simp only [hr] at h
    split at h
    · rcases fuel with _ | g
      · simp at h
      · simp only [NStep.branch.injEq] at h; omega
    · simp at h
  simp only [h66, if_false] at h
  by_cases h69 : t = 69
  · subst h69; simp only [if_true] at h
    rcases hr : rdv buf ((bump1 st).pos + 1) with _ | ⟨d, p2⟩ <;> (try simp only [hr] at h) <;> (try split at h) <;> (try simp at h)
  simp only [h69, if_false] at h
  by_cases h90 : t = 90
  · subst h90; simp only [if_true] at h; split at h <;> simp at h
  simp only [h90, if_false] at h
  by_cases h87 : t = 87
  · subst h87; simp only [if_true] at h; split at h <;> simp at h
  simp only [h87, if_false] at h
  by_cases h75 : t = 75
  · subst h75; simp only [if_true] at h
    rcases hr : rdv buf ((bump1 st).pos + 1) with _ | ⟨d, p2⟩ <;> (try simp only [hr] at h) <;> (try split at h) <;> (try simp at h)
  simp only [h75, if_false] at h
  by_cases h80 : t = 80
  · subst h80; simp only [if_true] at h
    rcases hr : rdList buf ((bump1 st).pos + 1) with _ | ⟨ds, p2⟩ <;> simp only [hr] at h
    · simp at h
    split at h
    · rcases hk : pack1 M ds (setPos1 p2 (bump1 st)) with _ | x <;> simp [hk] at h
    · simp at h
  simp only [h80, if_false] at h
  by_cases h83 : t = 83
  · subst h83; simp only [if_true] at h
    rcases h1 : rdList buf ((bump1 st).pos + 1) with _ | ⟨ds, p2⟩ <;> simp only [h1] at h
    · simp at h
    rcases h2 : rdv buf p2 with _ | ⟨ns, p3⟩ <;> simp only [h2] at h
    · simp at h
    rcases h3 : rdPairs buf ns p3 with _ | ⟨steps, p4⟩ <;> simp only [h3] at h
    · simp at h
    rcases h4 : rdv buf p4 with _ | ⟨td, p5⟩ <;> simp only [h4] at h
    · simp at h
    split at h
    · rcases hk : pack1 M ds (setPos1 p5 (bump1 st)) with _ | x <;> simp [hk] at h
    · simp at h
  simp only [h83, if_false] at h
  by_cases h81 : t = 81
  · subst h81; simp only [if_true] at h
    rcases h1 : rdList buf ((bump1 st).pos + 1) with _ | ⟨ds, p2⟩ <;> simp only [h1] at h
    · simp at h
    rcases h2 : rdv buf p2 with _ | ⟨kk, p3⟩ <;> simp only [h2] at h
    · simp at h
    rcases h3 : rdPairs buf kk p3 with _ | ⟨hint, p4⟩ <;> simp only [h3] at h
    · simp at h
    split at h
    · rcases hk : pack1 M ds (setPos1 p4 (bump1 st)) with _ | x <;> simp [hk] at h
    · simp at h
  simp only [h81, if_false] at h
  by_cases h88 : t = 88
  · subst h88; simp only [if_true] at h; split at h <;> simp at h
  simp [h88] at h

theorem winOn_prefix (D : ByteArray) (n lo hi : Nat) (hn : hi ≤ n) : WinOn (D.extract 0 n) 0 D lo hi := by
  intro i _ hi' hiD
  have hsz : (D.extract 0 n).size = min n D.size := by rw [ByteArray.size_extract]; omega
  have hi2 : i < (D.extract 0 n).size := by rw [hsz]; omega
  refine ⟨by omega, ?_⟩
  rw [Nat.zero_add, bget_extract hi2, Nat.zero_add]

/-- Node-level prefix locality (mutual, by fuel): a run that ends at position q reads only bytes < q. -/
theorem prefix_both (hQa : Stmt_rdvLocal) (hQb : Stmt_rdListLocal) (hQc : Stmt_rdPairsLocal) (D : ByteArray) :
    ∀ fuel : Nat,
      (∀ st st', node1qq M inc W G list D cutsOK grp mem P fuel st = some st' →
        st.pos < st'.pos ∧ st'.pos ≤ D.size ∧
        ∀ n, st'.pos ≤ n → node1qq M inc W G list (D.extract 0 n) cutsOK grp mem P fuel st = some st') ∧
      (∀ cs st st', st.pos ≤ D.size → kids1qq M inc W G list D cutsOK grp mem P fuel cs st = some st' →
        st.pos ≤ st'.pos ∧ st'.pos ≤ D.size ∧
        ∀ n, st'.pos ≤ n → kids1qq M inc W G list (D.extract 0 n) cutsOK grp mem P fuel cs st = some st') := by
  -- the node part at a given fuel, from the kids part at the predecessor fuel
  have hnode : ∀ fuel, (∀ f, fuel = f + 1 → ∀ cs st st', st.pos ≤ D.size →
        kids1qq M inc W G list D cutsOK grp mem P f cs st = some st' →
        st.pos ≤ st'.pos ∧ st'.pos ≤ D.size ∧
        ∀ n, st'.pos ≤ n → kids1qq M inc W G list (D.extract 0 n) cutsOK grp mem P f cs st = some st') →
      ∀ st st', node1qq M inc W G list D cutsOK grp mem P fuel st = some st' →
        st.pos < st'.pos ∧ st'.pos ≤ D.size ∧
        ∀ n, st'.pos ≤ n → node1qq M inc W G list (D.extract 0 n) cutsOK grp mem P fuel st = some st' := by
    intro fuel hk st st' h
    rw [node1qq_eq_step] at h
    rcases hns : nodeStepS M inc W G list cutsOK P D fuel st with _ | _ | s | ⟨f, ch, s⟩ <;> rw [hns] at h
    · simp [nsRes] at h
    · simp [nsRes] at h
    · simp only [nsRes, Option.some.injEq] at h
      subst h
      have hs : (nodeStepS M inc W G list cutsOK P D fuel st).st? = some s := by rw [hns]; rfl
      obtain ⟨hlt, hle⟩ := step_pos M inc W G list cutsOK P hQa hQb hQc D fuel st s hs
      refine ⟨hlt, hle, fun n hn => ?_⟩
      have := step_shift M inc W G list cutsOK P hQa hQb hQc D (D.extract 0 n) 0 fuel st s hs
        (winOn_prefix D n _ _ hn)
      rw [hns, shiftSt_zero] at this
      rw [node1qq_eq_step, this]
      simp [NStep.shift, nsRes, shiftSt_zero]
    · simp only [nsRes] at h
      rcases hkk : kids1qq M inc W G list D cutsOK grp mem P f ch s with _ | s1 <;> rw [hkk] at h
      · simp at h
      simp only [Option.map, Option.some.injEq] at h
      subst h
      have hs : (nodeStepS M inc W G list cutsOK P D fuel st).st? = some s := by rw [hns]; rfl
      obtain ⟨hlt, hle⟩ := step_pos M inc W G list cutsOK P hQa hQb hQc D fuel st s hs
      have hf := step_branch_fuel M inc W G list cutsOK P D fuel f ch st s hns
      obtain ⟨k1, k2, k3⟩ := hk f hf ch s s1 hle hkk
      refine ⟨by rw [restore1_pos]; omega, by rw [restore1_pos]; exact k2, fun n hn => ?_⟩
      rw [restore1_pos] at hn
      have := step_shift M inc W G list cutsOK P hQa hQb hQc D (D.extract 0 n) 0 fuel st s hs
        (winOn_prefix D n _ _ (by omega))
      rw [hns, shiftSt_zero] at this
      rw [node1qq_eq_step, this]
      simp only [NStep.shift, shiftSt_zero, nsRes, k3 n hn, Option.map]
  -- the kids part at a given fuel, from the node part at the same fuel
  have hkids : ∀ fuel, (∀ st st', node1qq M inc W G list D cutsOK grp mem P fuel st = some st' →
        st.pos < st'.pos ∧ st'.pos ≤ D.size ∧
        ∀ n, st'.pos ≤ n → node1qq M inc W G list (D.extract 0 n) cutsOK grp mem P fuel st = some st') →
      ∀ cs st st', st.pos ≤ D.size → kids1qq M inc W G list D cutsOK grp mem P fuel cs st = some st' →
        st.pos ≤ st'.pos ∧ st'.pos ≤ D.size ∧
        ∀ n, st'.pos ≤ n → kids1qq M inc W G list (D.extract 0 n) cutsOK grp mem P fuel cs st = some st' := by
    intro fuel hn cs
    induction cs with
    | nil =>
      intro st st' hle h
      rw [kids1qq_nil] at h
      simp only [Option.some.injEq] at h; subst h
      exact ⟨Nat.le_refl _, hle, fun n _ => by rw [kids1qq_nil]⟩
    | cons x cs ih =>
      intro st st' hle h
      rw [kids1qq_cons] at h
      rcases hnd : node1qq M inc W G list D cutsOK grp mem P fuel
          (hideCols ((mem.getD (grp.getD x 0) []).filter (fun c' => c' != x && st.avail.get! c' == 1)) (sel1 M x st))
        with _ | s
      · rw [hnd] at h; simp at h
      rw [hnd] at h
      simp only [Option.bind_some] at h
      obtain ⟨a1, a2, a3⟩ := hn _ _ hnd
      rw [hideCols_pos, sel1_pos] at a1
      have hp' : (desel1 M x (restore1 ((mem.getD (grp.getD x 0) []).filter (fun c' => c' != x && st.avail.get! c' == 1)) s)).pos ≤ D.size := by
        rw [desel1_pos, restore1_pos]; exact a2
      obtain ⟨b1, b2, b3⟩ := ih _ _ hp' h
      rw [desel1_pos, restore1_pos] at b1
      refine ⟨by omega, b2, fun n hn' => ?_⟩
      rw [kids1qq_cons, a3 n (by omega)]
      simp only [Option.bind_some]
      exact b3 n hn'
  intro fuel
  induction fuel with
  | zero =>
    have h0 := hnode 0 (fun f hf => by omega)
    exact ⟨h0, hkids 0 h0⟩
  | succ f ih =>
    have h1 := hnode (f + 1) (fun g hg => by
      have : g = f := by omega
      subst this; exact ih.2)
    exact ⟨h1, hkids (f + 1) h1⟩

/-- **QS1 from QS0.** -/
theorem bind_some_eq (o : Option St1) : o.bind some = o := by cases o <;> rfl

theorem streamTask_of_qs0 (hQa : Stmt_rdvLocal) (hQb : Stmt_rdListLocal) (hQc : Stmt_rdPairsLocal) :
    Stmt_streamTaskQ := by
  intro M W G list grp mem s fuel cs
  simp only []
  intro hacc
  let D := concatB cs
  let init : St1 := ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩
  let A := node1qq M (incOf M) W G list D false grp mem (mkQPre M) fuel init
  have h0 : InvS M (incOf M) W G list false grp mem (mkQPre M) D A (initS M s fuel) := by
    refine ⟨fun i _ _ hi => by simp [initS, ByteArray.size_empty] at hi, fun _ => ⟨?_, ?_⟩, fun h => by simp [initS] at h⟩
    · simp only [initS, denC, shiftSt_zero, denK]
      show (node1qq M (incOf M) W G list D false grp mem (mkQPre M) fuel init).bind some = A
      exact bind_some_eq _
    · simp [initS, ctlSt]
  have hfin := fold_inv M (incOf M) W G list false grp mem (mkQPre M) hQa hQb hQc D A cs (initS M s fuel) 0 h0
    (fun _ => by simp [initS, ByteArray.size_empty])
    (fun j hj => ⟨by show 0 + j < (concatB cs).size; omega, by show (concatB cs).get! (0 + j) = _; rw [Nat.zero_add]⟩)
  obtain ⟨st, hA, hpos⟩ := hfin.2.2 hacc
  obtain ⟨-, hle, hpre⟩ := (prefix_both M (incOf M) W G list false grp mem (mkQPre M) hQa hQb hQc D fuel).1
    init st hA
  have hc : (taskStreamQ M (incOf M) W G list false grp mem (mkQPre M) s fuel cs).consumed = st.pos := hpos.symm
  rw [hc]
  unfold task1qq
  have hn := hpre st.pos (Nat.le_refl _)
  show (match node1qq M (incOf M) W G list (D.extract 0 st.pos) false grp mem (mkQPre M) fuel init with
    | none => false | some st'' => st''.pos == (D.extract 0 st.pos).size) = true
  rw [hn]
  have hsz : (D.extract 0 st.pos).size = st.pos := by rw [ByteArray.size_extract]; omega
  simp [hsz]

end Proof

end Exec
end Code
end CDCert
