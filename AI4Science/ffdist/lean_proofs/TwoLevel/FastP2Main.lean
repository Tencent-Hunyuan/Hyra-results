/-
TwoLevel/FastP2Main.lean — Stage-1 end-to-end soundness proof for `ExecP2.taskP2`:
 - `nodeP2_ref` / `kidsP2_ref`: mutual simulation theorem refining `ExecF.node1` / `ExecF.kids1`
 - `taskP2_ref_execF`: `ExecP2.taskP2 (mkPreP2 (ofCols E)) (ofCols E) G list data W s fuel = true →
 ExecF.task1 (mkPre (ofCols E)) (ofCols E) W G list data s fuel = true`
 - `Stmt_fastP2Task` / `stmt_fastP2Task`: end-to-end theorem composing with proved `ExecF.stmt_fastTask`
 with ZERO extra free hypotheses.
Pure total safe Lean, 0 sorry, standard axioms only.
-/
import TwoLevel.ExecFastP2
import TwoLevel.FastP2Loc
import TwoLevel.FastP2LocExt
import TwoLevel.FastP2Leaf
import TwoLevel.FastMainF
import TwoLevel.ExecFastSpec
import Mathlib.Tactic

namespace CDCert
namespace TwoLevel

open Exec Fast

/-- **XFP2 (Stage-1 P2 fast task refinement).** Exact same arguments and hypotheses as `Stmt_fastTask`
(`E.WF` only, zero extra free hypotheses). -/
def Stmt_fastP2Task : Prop :=
  ∀ (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray) (s : Snap) (fuel : Nat),
    E.WF →
    ExecP2.taskP2 (ExecP2.mkPreP2 (ofCols E)) (ofCols E) G list data W s fuel = true →
    Exec.task1 (ofCols E) W G list data s fuel = true

namespace ExecP2
open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF

/-! ## Simulation relation and small helpers -/

structure P2Rel (E : Cols) (fuel : Nat) (w : UInt32) (st : StP2) (st1 : St1) : Prop where
  avail_eq : st.avail = st1.avail
  synd_eq : st.synd = st1.synd
  odd_eq : st.odd = st1.odd
  logm_eq : st.logm = st1.logm
  chosen_eq : st.chosen = st1.chosen
  pos_eq : st.pos.toNat = st1.pos
  nodes_eq : st.nodes = st1.nodes
  avail_sz : st.avail.size = E.n
  avail_bin : ∀ x, st.avail.get! x = 0 ∨ st.avail.get! x = 1
  loc_inv : LocInv (ofCols E) st.avail st.loc
  synd_inv : SyndOddInv (ofCols E) st.synd st.odd
  w_eq : w.toNat = st.chosen.length
  w_bound : st.chosen.length + fuel < 2 ^ 31
  dsBuf_sz : st.dsBuf.size = E.m + 1
  domBuf_sz : st.domBuf.size = E.m + 1

private lemma restore1_eq_foldl :
    ∀ (cs : List Nat) (st : St1),
      restore1 cs st = { st with avail := cs.foldl (fun a c => a.set! c 1) st.avail } := by
  intro cs
  induction cs with
  | nil => intro st; rfl
  | cons c cs ih =>
    intro st
    simp only [restore1, List.foldl_cons]
    exact ih { st with avail := st.avail.set! c 1 }

private lemma uint8_beq_toNat {b : UInt8} {k : Nat} (hk : k < 256) :
    (b == UInt8.ofNat k) = true ↔ b.toNat = k := by
  rw [beq_iff_eq]
  constructor
  · intro h; rw [h, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
  · intro h
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change b.toNat = (UInt8.ofNat k).toNat
    rw [h, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]

private lemma sub_u32_lt_iff {W w n : UInt32} (hW : W.toNat < 1024) (hw : w.toNat < 2 ^ 31)
    (hn : n.toNat ≤ 65536) (h : (W - w) < n) :
    w.toNat ≤ W.toNat ∧ W.toNat - w.toNat < n.toNat := by
  have hlt : (W - w).toNat < n.toNat := h
  rw [UInt32.toNat_sub] at hlt
  have hle : w.toNat ≤ W.toNat := by
    by_contra hgt
    have : 2 ^ 32 - w.toNat + W.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt this] at hlt
    omega
  have hmod : (2 ^ 32 - w.toNat + W.toNat) % 2 ^ 32 = W.toNat - w.toNat := by
    have : 2 ^ 32 - w.toNat + W.toNat = 2 ^ 32 + (W.toNat - w.toNat) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at hlt
  exact ⟨hle, hlt⟩

private lemma sub_u32_eq_iff {W w n : UInt32} (hW : W.toNat < 1024) (hw : w.toNat < 2 ^ 31)
    (hn : n.toNat ≤ 65536) (h : n = W - w) :
    w.toNat ≤ W.toNat ∧ n.toNat = W.toNat - w.toNat := by
  have heq : n.toNat = (W - w).toNat := congrArg UInt32.toNat h
  rw [UInt32.toNat_sub] at heq
  have hle : w.toNat ≤ W.toNat := by
    by_contra hgt
    have : 2 ^ 32 - w.toNat + W.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt this] at heq
    omega
  have hmod : (2 ^ 32 - w.toNat + W.toNat) % 2 ^ 32 = W.toNat - w.toNat := by
    have : 2 ^ 32 - w.toNat + W.toNat = 2 ^ 32 + (W.toNat - w.toNat) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at heq
  exact ⟨hle, heq⟩

/-! ## Mutual simulation theorem `nodeP2_ref` / `kidsP2_ref` -/

section Sim
variable (E : Cols) (hwf : E.WF) (P : PreP2) (hP : P = mkPreP2 (ofCols E)) (hokP : P.ok32 = true)
  (Wnat : Nat) (hW : Wnat < 1024) (G : Array (Array Nat)) (list : List (List Nat))
  (data : ByteArray) (hsz : data.size < 2147483648)

include hwf hP hokP hW hsz in
private lemma kidsP2_ref_step (f : Nat)
    (hnode_ih : ∀ (w : UInt32) (st : StP2) (st1 : St1),
      P2Rel E f w st st1 →
      let st' := nodeP2 P (ofCols E) Wnat.toUInt32 G list data f w st
      st'.ok = true →
      ∃ st1', ExecF.node1 P.fpre (ofCols E) Wnat G list data false f st1 = some st1' ∧
        st'.chosen = st.chosen ∧
        P2Rel E f w st' st1')
    (w : UInt32) (cs : List Nat) (hcs : ∀ c ∈ cs, c < E.n)
    (st : StP2) (st1 : St1) (hrel : P2Rel E (f + 1) w st st1) :
    let st' := kidsP2 P (ofCols E) Wnat.toUInt32 G list data f (w + 1) cs st
    st'.ok = true →
    ∃ st1', ExecF.kids1 P.fpre (ofCols E) Wnat G list data false f cs st1 = some st1' ∧
      st'.chosen = st.chosen ∧
      P2Rel E (f + 1) w st' st1' := by
  induction cs generalizing st st1 with
  | nil =>
    intro st' hok
    have hnil : st' = st := by unfold st' kidsP2; rfl
    rw [hnil]
    exact ⟨st1, by unfold ExecF.kids1; rfl, rfl, hrel⟩
  | cons c rest ih =>
    intro st' hok
    have hc : c < E.n := hcs c (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < E.n := fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have hst'_eq : st' = kidsP2 P (ofCols E) Wnat.toUInt32 G list data f (w + 1) (c :: rest) st := rfl
    unfold kidsP2 at hst'_eq
    dsimp only at hst'_eq
    set st_sel := selP2 (ofCols E) P c st
    set st_child := nodeP2 P (ofCols E) Wnat.toUInt32 G list data f (w + 1) st_sel
    by_cases hchild_ok : st_child.ok = true
    swap
    · rw [if_neg hchild_ok] at hst'_eq; rw [hst'_eq] at hok; exact absurd hok hchild_ok
    rw [if_pos hchild_ok] at hst'_eq
    have hsel := selP2_spec E hwf P hP hokP c hc st hrel.avail_sz hrel.avail_bin hrel.loc_inv hrel.synd_inv
    dsimp only at hsel
    have hw1 : (w + 1).toNat = (c :: st.chosen).length := by
      have := hrel.w_eq; have := hrel.w_bound
      rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]; simp; omega
    have hrel_sel : P2Rel E f (w + 1) st_sel (sel1 (ofCols E) c st1) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hsel.2.2.2.2.2.2.2.2.2.1,
              hsel.2.2.2.2.2.2.2.2.2.2.1, hsel.2.2.2.2.2.2.2.2.2.2.2.1,
              hsel.2.2.2.2.2.2.2.2.2.2.2.2, by rw [hsel.2.2.2.1]; exact hw1,
              by rw [hsel.2.2.2.1]; simp; have := hrel.w_bound; omega,
              by rw [hsel.2.2.2.2.2.2.2.1]; exact hrel.dsBuf_sz,
              by rw [hsel.2.2.2.2.2.2.2.2.1]; exact hrel.domBuf_sz⟩
      · dsimp only [sel1, st_sel]; rw [hsel.1, hrel.avail_eq]
      · dsimp only [sel1, st_sel]; rw [← hrel.synd_eq, ← hrel.odd_eq]; exact congrArg Prod.fst hsel.2.1
      · dsimp only [sel1, st_sel]; rw [← hrel.synd_eq, ← hrel.odd_eq]; exact congrArg Prod.snd hsel.2.1
      · dsimp only [sel1, st_sel]; rw [hsel.2.2.1, hrel.logm_eq]
      · dsimp only [sel1, st_sel]; rw [hsel.2.2.2.1, hrel.chosen_eq]
      · dsimp only [sel1, st_sel]; rw [hsel.2.2.2.2.1, hrel.pos_eq]
      · dsimp only [sel1, st_sel]; rw [hsel.2.2.2.2.2.1, hrel.nodes_eq]
    have hnode := hnode_ih (w + 1) st_sel (sel1 (ofCols E) c st1) hrel_sel hchild_ok
    rcases hnode with ⟨st1_child, hnodeF, hch_child, hrel_child⟩
    have hdes := deselP2_spec E hwf c hc st_child hrel_child.synd_inv
    dsimp only at hdes
    have hch_des : (deselP2 (ofCols E) c st_child).chosen = st.chosen := by
      rw [hdes.2.2.2.2.1, hch_child, hsel.2.2.2.1]; rfl
    have hrel_des : P2Rel E (f + 1) w (deselP2 (ofCols E) c st_child) (desel1 (ofCols E) c st1_child) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
              by rw [hdes.1]; exact hrel_child.avail_sz,
              by intro x; rw [hdes.1]; exact hrel_child.avail_bin x,
              by rw [hdes.1, hdes.2.2.1]; exact hrel_child.loc_inv,
              hdes.2.2.2.2.2.2.2.2.2.2,
              by rw [hch_des]; exact hrel.w_eq,
              by rw [hch_des]; exact hrel.w_bound,
              by rw [hdes.2.2.2.2.2.2.2.2.1]; exact hrel_child.dsBuf_sz,
              by rw [hdes.2.2.2.2.2.2.2.2.2.1]; exact hrel_child.domBuf_sz⟩
      · dsimp only [desel1]; rw [hdes.1]; exact hrel_child.avail_eq
      · dsimp only [desel1]; rw [← hrel_child.synd_eq, ← hrel_child.odd_eq]; exact congrArg Prod.fst hdes.2.1
      · dsimp only [desel1]; rw [← hrel_child.synd_eq, ← hrel_child.odd_eq]; exact congrArg Prod.snd hdes.2.1
      · dsimp only [desel1]; rw [hdes.2.2.2.1, hrel_child.logm_eq]
      · dsimp only [desel1]; rw [hdes.2.2.2.2.1, hrel_child.chosen_eq]
      · dsimp only [desel1]; rw [hdes.2.2.2.2.2.1, hrel_child.pos_eq]
      · dsimp only [desel1]; rw [hdes.2.2.2.2.2.2.1, hrel_child.nodes_eq]
    have hrest_ref := ih hrest (deselP2 (ofCols E) c st_child)
      (desel1 (ofCols E) c st1_child) hrel_des (by rw [← hst'_eq]; exact hok)
    rcases hrest_ref with ⟨st1_end, hkidsF, hch_end, hrel_end⟩
    refine ⟨st1_end, ?_, by rw [hst'_eq, hch_end, hch_des], by rw [hst'_eq]; exact hrel_end⟩
    unfold ExecF.kids1
    rw [hnodeF]
    exact hkidsF

include hwf hP hokP hW hsz in
theorem nodeP2_ref (fuel : Nat) (w : UInt32) (st : StP2) (st1 : St1)
    (hrel : P2Rel E fuel w st st1) :
    let st' := nodeP2 P (ofCols E) Wnat.toUInt32 G list data fuel w st
    st'.ok = true →
    ∃ st1', ExecF.node1 P.fpre (ofCols E) Wnat G list data false fuel st1 = some st1' ∧
      st'.chosen = st.chosen ∧
      P2Rel E fuel w st' st1' := by
  induction fuel using Nat.strongRecOn generalizing w st st1 with
  | ind fuel ih =>
  intro st' hok
  have hok' : (mkPreP2 (ofCols E)).ok32 = true := hP ▸ hokP
  have ⟨hmax, hm_lt, hPm, hPf⟩ := mkPreP2_ok32_props (ofCols E) hok'
  rw [← hP] at hPm hPf
  change E.m < 65536 at hm_lt
  have hW_toNat : Wnat.toUInt32.toNat = Wnat := by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rcases st with ⟨avail, synd, loc, odd, logm, chosen, pos, nodes0, ok0, dsBuf, domBuf⟩
  have hst'_eq : st' = nodeP2 P (ofCols E) Wnat.toUInt32 G list data fuel w
      ⟨avail, synd, loc, odd, logm, chosen, pos, nodes0, ok0, dsBuf, domBuf⟩ := rfl
  unfold nodeP2 at hst'_eq
  dsimp only at hst'_eq
  by_cases hpos : pos.toNat < data.size
  swap
  · rw [if_neg hpos] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
  rw [if_pos hpos] at hst'_eq
  have hp1_toNat : (pos + 1).toNat = pos.toNat + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have hpos1 : (bump1 st1).pos < data.size := by
    simp only [bump1, ← hrel.pos_eq]; exact hpos
  have ht_eq : (data.get! (bump1 st1).pos) = data.get! pos.toNat := by
    simp only [bump1, ← hrel.pos_eq]
  have hpair : ∀ a b, a < (ofCols E).m → b < (ofCols E).m →
      ((loc.getD a 0 &&& P.sharedMask.getD (a * P.m.toNat + b) 0) == 0) =
      (P.fpre.shared.getD (a * (ofCols E).m + b) []).all (fun c => avail.get! c == 0) :=
    fun a b ha hb => loc_pairOK (ofCols E) P hP hokP avail loc hrel.loc_inv hrel.avail_bin a b ha hb
  set t := data.get! pos.toNat
  -- Branch 1: 'P' (80)
  by_cases ht80 : (t == 80) = true
  · rw [if_pos ht80] at hst'_eq
    have ht_nat : t.toNat = 80 := (uint8_beq_toNat (k := 80) (by decide)).mp ht80
    by_cases hr : rdv64 data (pos + 1) = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'_eq
      set n := rdvVal (rdv64 data (pos + 1))
      set p2 := rdvPos (rdv64 data (pos + 1))
      by_cases hcond : (decide (Wnat.toUInt32 - w < n) && decide (n.toNat ≤ dsBuf.size)) = true
      swap
      · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hcond] at hst'_eq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hcap_ds : n.toNat ≤ dsBuf.size := hcond.2
      have hn_le : n.toNat ≤ 65536 := by have := hrel.dsBuf_sz; dsimp at this; omega
      have hw_lt : w.toNat < 2 ^ 31 := by have := hrel.w_eq; have := hrel.w_bound; dsimp at *; omega
      have ⟨_, hWn⟩ := sub_u32_lt_iff (by rw [hW_toNat]; exact hW) hw_lt hn_le hcond.1
      rw [hW_toNat, hrel.w_eq] at hWn
      have hn_pos : 0 < n.toNat := by omega
      have ⟨hrdv_n, _⟩ := rdv64_sound_rdvF data (pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_n
      have hpl := checkPLoop_sound (ofCols E) P hP hokP data synd avail hsz loc hpair n hn_pos p2 dsBuf domBuf
        odd logm (nodes0 + 1) chosen hcap_ds (by rw [← hst'_eq]; exact hok)
      rcases hpl with ⟨ds, hrd_ds, hp_le, hlen_ds, hnd_ds, hall_ds, hpk_ds,
                       hav_e, hsy_e, hloc_e, hodd_e, hlog_e, hch_e, hnod_e, hdom_e, hds_sz'⟩
      rw [← hst'_eq] at hrd_ds hp_le hav_e hsy_e hloc_e hodd_e hlog_e hch_e hnod_e hdom_e hds_sz'
      have hrdList : ExecF.rdListF data (pos.toNat + 1) = some (ds, st'.pos.toNat) := by
        unfold ExecF.rdListF; rw [hrdv_n]; exact hrd_ds
      refine ⟨setPos1 st'.pos.toNat (bump1 st1), ?_, hch_e, ?_⟩
      · unfold ExecF.node1
        rw [if_pos hpos1]
        dsimp only
        rw [ht_eq, ht_nat]
        simp only [show (80 : Nat) ≠ 66 by decide, show (80 : Nat) ≠ 69 by decide,
          show (80 : Nat) ≠ 90 by decide, show (80 : Nat) ≠ 87 by decide,
          show (80 : Nat) ≠ 75 by decide, ↓reduceIte]
        simp only [bump1, ← hrel.pos_eq, ← hrel.chosen_eq, ← hrel.synd_eq, ← hrel.avail_eq]
        rw [hrdList]
        dsimp only
        have hcondF : (decide (Wnat - chosen.length < ds.length) && nodupN ds &&
            ds.all (fun d => decide (d < (ofCols E).m) && synd.get! d == 1)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          dsimp only at hWn
          exact ⟨⟨by omega, hnd_ds⟩, hall_ds⟩
        rw [if_pos hcondF, if_pos hpk_ds]
      · exact ⟨by rw [hav_e]; exact hrel.avail_eq,
               by rw [hsy_e]; exact hrel.synd_eq,
               by rw [hodd_e]; exact hrel.odd_eq,
               by rw [hlog_e]; exact hrel.logm_eq,
               by rw [hch_e]; exact hrel.chosen_eq,
               rfl,
               by rw [hnod_e]; exact congrArg (· + 1) hrel.nodes_eq,
               by rw [hav_e]; exact hrel.avail_sz,
               by intro x; rw [hav_e]; exact hrel.avail_bin x,
               by rw [hav_e, hloc_e]; exact hrel.loc_inv,
               by rw [hsy_e, hodd_e]; exact hrel.synd_inv,
               by rw [hch_e]; exact hrel.w_eq,
               by rw [hch_e]; exact hrel.w_bound,
               by rw [hds_sz']; exact hrel.dsBuf_sz,
               by rw [hdom_e]; exact hrel.domBuf_sz⟩
  rw [if_neg ht80] at hst'_eq
  -- Branch 2: 'S' (83)
  by_cases ht83 : (t == 83) = true
  · rw [if_pos ht83] at hst'_eq
    have ht_nat : t.toNat = 83 := (uint8_beq_toNat (k := 83) (by decide)).mp ht83
    by_cases hr : rdv64 data (pos + 1) = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'_eq
      set n := rdvVal (rdv64 data (pos + 1))
      set p2 := rdvPos (rdv64 data (pos + 1))
      by_cases hcond : ((n == Wnat.toUInt32 - w) && decide (0 < n) && decide (n.toNat ≤ dsBuf.size)) = true
      swap
      · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hcond] at hst'_eq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      have hcap_ds : n.toNat ≤ dsBuf.size := hcond.2
      have hcap_dom : n.toNat ≤ domBuf.size := by
        have h1 := hrel.dsBuf_sz; have h2 := hrel.domBuf_sz; dsimp at h1 h2; omega
      have hn_le : n.toNat ≤ 65536 := by have := hrel.dsBuf_sz; dsimp at this; omega
      have hw_lt : w.toNat < 2 ^ 31 := by have := hrel.w_eq; have := hrel.w_bound; dsimp at *; omega
      have ⟨_, hWn⟩ := sub_u32_eq_iff (by rw [hW_toNat]; exact hW) hw_lt hn_le hcond.1.1
      rw [hW_toNat, hrel.w_eq] at hWn
      have hn_pos : 0 < n.toNat := hcond.1.2
      have ⟨hrdv_n, _⟩ := rdv64_sound_rdvF data (pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_n
      have hs := checkSReadDs_sound (ofCols E) P hP hokP data synd avail hsz loc hrel.loc_inv.2
        hpair n p2 dsBuf domBuf odd logm (nodes0 + 1) chosen hcap_ds hcap_dom
        (by rw [← hst'_eq]; exact hok)
      rcases hs with ⟨ds, ns, steps, td, p2', p3, p4, hrd_ds, hrd_ns, hrd_st, hrd_td, hp_le,
                      hlen_ds, hnd_ds, hall_ds, hpk_ds, hwipe,
                      hav_e, hsy_e, hloc_e, hodd_e, hlog_e, hch_e, hnod_e, hds_sz', hdom_sz'⟩
      rw [← hst'_eq] at hrd_td hp_le hav_e hsy_e hloc_e hodd_e hlog_e hch_e hnod_e hds_sz' hdom_sz'
      have hrdList : ExecF.rdListF data (pos.toNat + 1) = some (ds, p2') := by
        unfold ExecF.rdListF; rw [hrdv_n]; exact hrd_ds
      refine ⟨setPos1 st'.pos.toNat (bump1 st1), ?_, hch_e, ?_⟩
      · unfold ExecF.node1
        rw [if_pos hpos1]
        dsimp only
        rw [ht_eq, ht_nat]
        simp only [show (83 : Nat) ≠ 66 by decide, show (83 : Nat) ≠ 69 by decide,
          show (83 : Nat) ≠ 90 by decide, show (83 : Nat) ≠ 87 by decide,
          show (83 : Nat) ≠ 75 by decide, show (83 : Nat) ≠ 80 by decide, ↓reduceIte]
        have hpos_b : (bump1 st1).pos + 1 = pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
        rw [hpos_b, hrdList]
        dsimp only
        rw [hrd_ns]
        dsimp only
        rw [hrd_st]
        dsimp only
        rw [hrd_td]
        dsimp only
        have hwipe_b : ExecF.wipeB P.fpre (ofCols E) (bump1 st1) ds steps td = true :=
          hwipe (bump1 st1) (by simpa [bump1] using hrel.avail_eq.symm)
            (by simpa [bump1] using hrel.synd_eq.symm)
        have hchosen_b : (bump1 st1).chosen = chosen := hrel.chosen_eq.symm
        have hsynd_b : (bump1 st1).synd = synd := hrel.synd_eq.symm
        have hcondF : (decide (ds.length = Wnat - (bump1 st1).chosen.length) &&
            decide (0 < ds.length) && nodupN ds &&
            ds.all (fun d => decide (d < (ofCols E).m) && (bump1 st1).synd.get! d == 1) &&
            ExecF.wipeB P.fpre (ofCols E) (bump1 st1) ds steps td) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          dsimp only at hWn
          refine ⟨⟨⟨⟨?_, ?_⟩, hnd_ds⟩, ?_⟩, hwipe_b⟩
          · rw [hchosen_b]; omega
          · omega
          · rw [hsynd_b]; exact hall_ds
        rw [if_pos hcondF]
        have hpk_b : ExecF.packP P.fpre (bump1 st1).avail ds = true := by
          simpa [bump1, ← hrel.avail_eq] using hpk_ds
        rw [if_pos hpk_b]
      · exact ⟨by rw [hav_e]; exact hrel.avail_eq,
               by rw [hsy_e]; exact hrel.synd_eq,
               by rw [hodd_e]; exact hrel.odd_eq,
               by rw [hlog_e]; exact hrel.logm_eq,
               by rw [hch_e]; exact hrel.chosen_eq,
               rfl,
               by rw [hnod_e]; exact congrArg (· + 1) hrel.nodes_eq,
               by rw [hav_e]; exact hrel.avail_sz,
               by intro x; rw [hav_e]; exact hrel.avail_bin x,
               by rw [hav_e, hloc_e]; exact hrel.loc_inv,
               by rw [hsy_e, hodd_e]; exact hrel.synd_inv,
               by rw [hch_e]; exact hrel.w_eq,
               by rw [hch_e]; exact hrel.w_bound,
               by rw [hds_sz']; exact hrel.dsBuf_sz,
               by rw [hdom_sz']; exact hrel.domBuf_sz⟩
  rw [if_neg ht83] at hst'_eq
  -- Branch 3: 'B' (66)
  by_cases ht66 : (t == 66) = true
  · rw [if_pos ht66] at hst'_eq
    have ht_nat : t.toNat = 66 := (uint8_beq_toNat (k := 66) (by decide)).mp ht66
    by_cases hr : rdv64 data (pos + 1) = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'_eq
      set d := rdvVal (rdv64 data (pos + 1))
      set p2 := rdvPos (rdv64 data (pos + 1))
      by_cases hcond : (decide (d < P.m) && synd.get! d.toNat == 1) = true
      swap
      · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hcond] at hst'_eq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hd_lt : d.toNat < (ofCols E).m := by rw [← hPm]; exact hcond.1
      have ⟨hrdv_d, _⟩ := rdv64_sound_rdvF data (pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_d
      cases fuel with
      | zero => dsimp only at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      | succ f =>
        dsimp only at hst'_eq
        set choices := ((ofCols E).touch.getD d.toNat []).filter (fun c => avail.get! c == 1)
        set st_mid := kidsP2 P (ofCols E) Wnat.toUInt32 G list data f (w + 1) choices
          ⟨avail, synd, loc, odd, logm, chosen, p2, nodes0 + 1, true, dsBuf, domBuf⟩
        by_cases hmid_ok : st_mid.ok = true
        swap
        · rw [if_neg hmid_ok] at hst'_eq; rw [hst'_eq] at hok; exact absurd hok hmid_ok
        rw [if_pos hmid_ok] at hst'_eq
        have hch_lt : ∀ c ∈ choices, c < E.n := by
          intro c hc
          have hmem : c ∈ (ofCols E).touch.getD d.toNat [] := (List.mem_filter.mp hc).1
          exact ((ofCols_touch_mem E hwf c d.toNat hd_lt).mp hmem).1
        have hrel_mid0 : P2Rel E (f + 1) w
            ⟨avail, synd, loc, odd, logm, chosen, p2, nodes0 + 1, true, dsBuf, domBuf⟩
            (setPos1 p2.toNat (bump1 st1)) :=
          ⟨hrel.avail_eq, hrel.synd_eq, hrel.odd_eq, hrel.logm_eq, hrel.chosen_eq,
           rfl, congrArg (· + 1) hrel.nodes_eq,
           hrel.avail_sz, hrel.avail_bin, hrel.loc_inv, hrel.synd_inv,
           hrel.w_eq, hrel.w_bound, hrel.dsBuf_sz, hrel.domBuf_sz⟩
        have hkids := kidsP2_ref_step E hwf P hP hokP Wnat hW G list data hsz f
          (fun w' st' st1' hrel' => ih f (Nat.lt_succ_self f) w' st' st1' hrel')
          w choices hch_lt
          ⟨avail, synd, loc, odd, logm, chosen, p2, nodes0 + 1, true, dsBuf, domBuf⟩
          (setPos1 p2.toNat (bump1 st1)) hrel_mid0 hmid_ok
        rcases hkids with ⟨st1_mid, hkidsF, hch_mid, hrel_mid⟩
        have hrest := restoreP2_spec E hwf P hP hokP choices hch_lt st_mid
          hrel_mid.avail_sz hrel_mid.avail_bin hrel_mid.loc_inv
        dsimp only at hrest
        rw [← hst'_eq] at hrest
        refine ⟨restore1 choices st1_mid, ?_, by rw [hrest.2.2.2.2.1]; exact hch_mid, ?_⟩
        · unfold ExecF.node1
          rw [if_pos hpos1]
          dsimp only
          rw [ht_eq, ht_nat, if_pos rfl]
          have hpos_b : (bump1 st1).pos + 1 = pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
          rw [hpos_b, hrdv_d]
          dsimp only
          have hcondF : (decide (d.toNat < (ofCols E).m) && (bump1 st1).synd.get! d.toNat == 1) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, bump1, ← hrel.synd_eq]
            exact ⟨hd_lt, hcond.2⟩
          rw [if_pos hcondF]
          have hch_eq : List.filter (fun c => (bump1 st1).avail.get! c == 1) ((ofCols E).touch.getD d.toNat []) = choices := by
            simp [choices, bump1, ← hrel.avail_eq]
          rw [hch_eq, hkidsF]
        · have hr1 := restore1_eq_foldl choices st1_mid
          exact ⟨by rw [hrest.1, hr1, hrel_mid.avail_eq],
                 by rw [hrest.2.1, hr1]; exact hrel_mid.synd_eq,
                 by rw [hrest.2.2.1, hr1]; exact hrel_mid.odd_eq,
                 by rw [hrest.2.2.2.1, hr1]; exact hrel_mid.logm_eq,
                 by rw [hrest.2.2.2.2.1, hr1]; exact hrel_mid.chosen_eq,
                 by rw [hrest.2.2.2.2.2.1, hr1]; exact hrel_mid.pos_eq,
                 by rw [hrest.2.2.2.2.2.2.1, hr1]; exact hrel_mid.nodes_eq,
                 hrest.2.2.2.2.2.2.2.2.2.2.1,
                 hrest.2.2.2.2.2.2.2.2.2.2.2.1,
                 hrest.2.2.2.2.2.2.2.2.2.2.2.2,
                 by rw [hrest.2.1, hrest.2.2.1]; exact hrel_mid.synd_inv,
                 by rw [hrest.2.2.2.2.1]; exact hrel_mid.w_eq,
                 by rw [hrest.2.2.2.2.1]; exact hrel_mid.w_bound,
                 by rw [hrest.2.2.2.2.2.2.2.2.1]; exact hrel_mid.dsBuf_sz,
                 by rw [hrest.2.2.2.2.2.2.2.2.2.1]; exact hrel_mid.domBuf_sz⟩
  rw [if_neg ht66] at hst'_eq
  -- Branch 4: 'W' (87)
  by_cases ht87 : (t == 87) = true
  · rw [if_pos ht87] at hst'_eq
    have ht_nat : t.toNat = 87 := (uint8_beq_toNat (k := 87) (by decide)).mp ht87
    by_cases hcond : (decide (odd > 0) && decide (Wnat.toUInt32 ≤ w)) = true
    swap
    · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    rw [if_pos hcond] at hst'_eq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hWle : Wnat ≤ chosen.length := by
      have h1 : Wnat.toUInt32.toNat ≤ w.toNat := hcond.2
      rw [hW_toNat, hrel.w_eq] at h1; exact h1
    refine ⟨setPos1 (pos.toNat + 1) (bump1 st1), ?_, by rw [hst'_eq], ?_⟩
    · unfold ExecF.node1
      rw [if_pos hpos1]
      dsimp only
      rw [ht_eq, ht_nat]
      simp only [show (87 : Nat) ≠ 66 by decide, show (87 : Nat) ≠ 69 by decide,
        show (87 : Nat) ≠ 90 by decide, ↓reduceIte]
      simp only [bump1, ← hrel.pos_eq, ← hrel.odd_eq, ← hrel.chosen_eq]
      rw [if_pos (by simp [hcond.1, hWle])]
    · rw [hst'_eq]
      exact ⟨hrel.avail_eq, hrel.synd_eq, hrel.odd_eq, hrel.logm_eq, hrel.chosen_eq,
             hp1_toNat, congrArg (· + 1) hrel.nodes_eq,
             hrel.avail_sz, hrel.avail_bin, hrel.loc_inv, hrel.synd_inv,
             hrel.w_eq, hrel.w_bound, hrel.dsBuf_sz, hrel.domBuf_sz⟩
  rw [if_neg ht87] at hst'_eq
  -- Branch 5: 'K' (75)
  by_cases ht75 : (t == 75) = true
  · rw [if_pos ht75] at hst'_eq
    have ht_nat : t.toNat = 75 := (uint8_beq_toNat (k := 75) (by decide)).mp ht75
    by_cases hr : rdv64 data (pos + 1) = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'_eq
      set d := rdvVal (rdv64 data (pos + 1))
      set p2 := rdvPos (rdv64 data (pos + 1))
      by_cases hcond : (decide (d < P.m) && synd.get! d.toNat == 1 && loc.getD d.toNat 0 == 0) = true
      swap
      · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hcond] at hst'_eq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hd_lt : d.toNat < (ofCols E).m := by rw [← hPm]; exact hcond.1.1
      have hK := loc_zero_iff_K (ofCols E) avail loc hrel.loc_inv d.toNat hd_lt hrel.avail_bin
      rw [hcond.2] at hK
      have ⟨hrdv_d, _⟩ := rdv64_sound_rdvF data (pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_d
      refine ⟨setPos1 p2.toNat (bump1 st1), ?_, by rw [hst'_eq], ?_⟩
      · unfold ExecF.node1
        rw [if_pos hpos1]
        dsimp only
        rw [ht_eq, ht_nat]
        simp only [show (75 : Nat) ≠ 66 by decide, show (75 : Nat) ≠ 69 by decide,
          show (75 : Nat) ≠ 90 by decide, show (75 : Nat) ≠ 87 by decide, ↓reduceIte]
        have hpos_b : (bump1 st1).pos + 1 = pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
        rw [hpos_b, hrdv_d]
        dsimp only
        have hcondF : (decide (d.toNat < (ofCols E).m) && (bump1 st1).synd.get! d.toNat == 1 &&
            ((ofCols E).touch.getD d.toNat []).all (fun c => (bump1 st1).avail.get! c == 0)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, bump1, ← hrel.synd_eq, ← hrel.avail_eq]
          exact ⟨⟨hd_lt, hcond.1.2⟩, hK.symm⟩
        rw [if_pos hcondF]
      · rw [hst'_eq]
        exact ⟨hrel.avail_eq, hrel.synd_eq, hrel.odd_eq, hrel.logm_eq, hrel.chosen_eq,
               rfl, congrArg (· + 1) hrel.nodes_eq,
               hrel.avail_sz, hrel.avail_bin, hrel.loc_inv, hrel.synd_inv,
               hrel.w_eq, hrel.w_bound, hrel.dsBuf_sz, hrel.domBuf_sz⟩
  rw [if_neg ht75] at hst'_eq
  -- Branch 6: 'Z' (90)
  by_cases ht90 : (t == 90) = true
  · rw [if_pos ht90] at hst'_eq
    have ht_nat : t.toNat = 90 := (uint8_beq_toNat (k := 90) (by decide)).mp ht90
    by_cases hcond : (odd == 0 && logm == 0) = true
    swap
    · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    rw [if_pos hcond] at hst'_eq
    refine ⟨setPos1 (pos.toNat + 1) (bump1 st1), ?_, by rw [hst'_eq], ?_⟩
    · unfold ExecF.node1
      rw [if_pos hpos1]
      dsimp only
      rw [ht_eq, ht_nat]
      simp only [show (90 : Nat) ≠ 66 by decide, show (90 : Nat) ≠ 69 by decide, ↓reduceIte]
      simp only [bump1, ← hrel.pos_eq, ← hrel.odd_eq, ← hrel.logm_eq]
      rw [if_pos hcond]
    · rw [hst'_eq]
      exact ⟨hrel.avail_eq, hrel.synd_eq, hrel.odd_eq, hrel.logm_eq, hrel.chosen_eq,
             hp1_toNat, congrArg (· + 1) hrel.nodes_eq,
             hrel.avail_sz, hrel.avail_bin, hrel.loc_inv, hrel.synd_inv,
             hrel.w_eq, hrel.w_bound, hrel.dsBuf_sz, hrel.domBuf_sz⟩
  rw [if_neg ht90] at hst'_eq
  -- Branch 7: 'E' (69)
  by_cases ht69 : (t == 69) = true
  · rw [if_pos ht69] at hst'_eq
    have ht_nat : t.toNat = 69 := (uint8_beq_toNat (k := 69) (by decide)).mp ht69
    by_cases hr : rdv64 data (pos + 1) = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'_eq
      set g := (rdvVal (rdv64 data (pos + 1))).toNat
      set p2 := rdvPos (rdv64 data (pos + 1))
      by_cases hcond : (odd == 0 && logm != 0 && decide (g < G.size) &&
          list.contains (imageSorted (G.getD g #[]) chosen)) = true
      swap
      · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hcond] at hst'_eq
      have ⟨hrdv_g, _⟩ := rdv64_sound_rdvF data (pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_g
      refine ⟨setPos1 p2.toNat (bump1 st1), ?_, by rw [hst'_eq], ?_⟩
      · unfold ExecF.node1
        rw [if_pos hpos1]
        dsimp only
        rw [ht_eq, ht_nat]
        simp only [show (69 : Nat) ≠ 66 by decide, ↓reduceIte]
        have hpos_b : (bump1 st1).pos + 1 = pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
        rw [hpos_b, hrdv_g]
        dsimp only
        simp only [bump1, ← hrel.odd_eq, ← hrel.logm_eq, ← hrel.chosen_eq]
        rw [if_pos hcond]
      · rw [hst'_eq]
        exact ⟨hrel.avail_eq, hrel.synd_eq, hrel.odd_eq, hrel.logm_eq, hrel.chosen_eq,
               rfl, congrArg (· + 1) hrel.nodes_eq,
               hrel.avail_sz, hrel.avail_bin, hrel.loc_inv, hrel.synd_inv,
               hrel.w_eq, hrel.w_bound, hrel.dsBuf_sz, hrel.domBuf_sz⟩
  rw [if_neg ht69] at hst'_eq
  rw [hst'_eq] at hok; exact Bool.noConfusion hok
end Sim

/-! ## Top-level refinement theorems -/

theorem taskP2_ref_execF (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat))
    (data : ByteArray) (s : Snap) (fuel : Nat) (hwf : E.WF)
    (h : taskP2 (mkPreP2 (ofCols E)) (ofCols E) G list data W s fuel = true) :
    ExecF.task1 (ExecF.mkPre (ofCols E)) (ofCols E) W G list data s fuel = true := by
  unfold taskP2 at h
  set P := mkPreP2 (ofCols E)
  by_cases hguard : (P.ok32 && decide (data.size < 2147483648) && decide (W < 1024) &&
      (s.avail.size == (ofCols E).n) && (s.synd.size == (ofCols E).m) &&
      decide (s.chosen.length + fuel < 2147483648) &&
      availOKAux s.avail (ofCols E).n && syndOKAux s.synd (ofCols E).m s.odd) = true
  · rw [if_pos hguard] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hguard
    rcases hguard with ⟨⟨⟨⟨⟨⟨⟨hokP, hsz⟩, hW⟩, hav_sz⟩, hsy_sz⟩, hw_bnd⟩, hav_ok⟩, hsy_ok⟩
    have ⟨hmax, _, _, hPf⟩ := mkPreP2_ok32_props (ofCols E) hokP
    unfold taskP2Nodes at h
    dsimp only at h
    set loc0 := initLoc (ofCols E) s.avail
    set st0 : StP2 := ⟨s.avail, s.synd, loc0, s.odd, s.logm, s.chosen, 0, 0, true,
                       Array.replicate ((ofCols E).m + 1) 0, Array.replicate ((ofCols E).m + 1) 0⟩
    set st := nodeP2 P (ofCols E) W.toUInt32 G list data fuel s.chosen.length.toUInt32 st0
    by_cases hst_ok : (st.ok && (st.pos.toNat == data.size)) = true
    swap
    · rw [if_neg hst_ok] at h; exact Bool.noConfusion h
    simp only [Bool.and_eq_true, beq_iff_eq] at hst_ok
    have hloc0 : LocInv (ofCols E) s.avail loc0 := initLoc_locInv (ofCols E) s.avail hmax
    have hav_bin : ∀ x, s.avail.get! x = 0 ∨ s.avail.get! x = 1 :=
      availOKAux_sound s.avail (ofCols E).n hav_ok hav_sz
    have hsy_s := syndOKAux_sound s.synd (ofCols E).m s.odd hsy_ok
    have hsy_inv : SyndOddInv (ofCols E) s.synd s.odd := ⟨hsy_sz, hsy_s.1, hsy_s.2⟩
    have hw_eq : s.chosen.length.toUInt32.toNat = s.chosen.length := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    let st1_0 : St1 := ⟨s.avail, s.synd, ByteArray.mk (Array.replicate (ofCols E).n 0),
                        s.odd, s.logm, s.chosen, 0, 0, []⟩
    have hrel0 : P2Rel E fuel s.chosen.length.toUInt32 st0 st1_0 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hav_sz, hav_bin, hloc0, hsy_inv,
       hw_eq, by omega, by simp [st0], by simp [st0]⟩
    have hnode := nodeP2_ref E hwf P rfl hokP W hW G list data hsz fuel
      s.chosen.length.toUInt32 st0 st1_0 hrel0 hst_ok.1
    rcases hnode with ⟨st1', hnodeF, _, hrel'⟩
    unfold ExecF.task1
    rw [← hPf]
    change (match ExecF.node1 P.fpre (ofCols E) W G list data false fuel st1_0 with
            | none => false
            | some st => st.pos == data.size) = true
    rw [hnodeF]
    simp only [beq_iff_eq]
    rw [← hrel'.pos_eq]
    exact hst_ok.2
  · rw [if_neg hguard] at h
    have hPf : P.fpre = ExecF.mkPre (ofCols E) := rfl
    rw [← hPf]; exact h

theorem taskP2Checked_isSome (P : PreP2) (M : Mx) (G : Array (Array Nat)) (list : List (List Nat))
    (data : ByteArray) (Wnat : Nat) (s : Snap) (fuel : Nat) :
    (taskP2Checked P M G list data Wnat s fuel).isSome = taskP2 P M G list data Wnat s fuel := by
  unfold taskP2Checked taskP2 ExecF.task1
  split_ifs with h
  · rfl
  · cases ExecF.node1 P.fpre M Wnat G list data false fuel
      ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩ with
    | none => rfl
    | some st => by_cases hp : (st.pos == data.size) = true <;> simp [hp]

theorem stmt_fastP2Task : Stmt_fastP2Task := by
  intro E W G list data s fuel hwf h
  exact ExecF.stmt_fastTask E W G list data s fuel hwf
    (taskP2_ref_execF E W G list data s fuel hwf h)

theorem stmt_fastP2TaskChecked :
    ∀ (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray) (s : Snap) (fuel : Nat),
      E.WF →
      (ExecP2.taskP2Checked (ExecP2.mkPreP2 (ofCols E)) (ofCols E) G list data W s fuel).isSome = true →
      Exec.task1 (ofCols E) W G list data s fuel = true := by
  intro E W G list data s fuel hwf h
  rw [taskP2Checked_isSome] at h
  exact stmt_fastP2Task E W G list data s fuel hwf h

end ExecP2
end TwoLevel
end CDCert
