/-
TwoLevel/FastP6Leaf.lean — Machine-checked soundness of the general `Vec`/`Fin`-indexed leaf loops
in `TwoLevel/ExecFastP6.lean` (`scanB32`, `anyDomZero`, `nodupAndPairOK`, `checkPLoop`, `checkSSteps`,
`checkSReadDs`) against frozen `ExecF` (`packP`, `wipeB`), re-exporting `FastP6Unroll` (`checkP2..P5`,
`checkS3..S5`).
Pure total safe Lean, 0 sorry, standard axioms only.
-/
import TwoLevel.ExecFastP6
import TwoLevel.FastP6Unroll
import Mathlib.Tactic

namespace CDCert.TwoLevel.ExecP6
open CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF

/-! ## 1. `Vec` helpers & `ExecP6.scanB32` / `anyDomZero` / `nodupAndPairOK` -/

private lemma vec_set_get {α : Type} {m : Nat} (v : Vec α m) (i j : Nat) (x : α)
    (hi : i < m) (hj : j < m) :
    (v.set i x hi).get j hj = if i = j then x else v.get j hj := by
  unfold Vec.set Vec.get
  dsimp only
  rw [Array.getElem_set]

def optBoolOfU8 : UInt8 → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

lemma scanB32_p6_eq {m : Nat} (P : Pre) (hPm : P.m = m)
    (crow : Vec UInt32 m) (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (dsF DF : Array Nat) (d cnt i : Nat) (hcnt : cnt ≤ m)
    (hDF_sz : DF.size = cnt)
    (hcov : ∀ (e : Nat) (he : e < m), (crow.get e he).toNat = P.covT.getD (e * m + d) 0)
    (hds_eq : ∀ (j : Nat) (hj : j < cnt), (ds.get j (Nat.lt_of_lt_of_le hj hcnt)).val = dsF.getD j 0)
    (hD_eq : ∀ (j : Nat) (hj : j < cnt), (D.get j (Nat.lt_of_lt_of_le hj hcnt)).toNat = DF.getD j 0) :
    ∀ (j : Nat) (par : Bool),
      optBoolOfU8 (scanB32 crow ds D cnt hcnt i j (if par then 1 else 0)) =
        ExecF.scanB P dsF DF d i j par := by
  have hmeas : ∀ k j (par : Bool), cnt - j = k →
      optBoolOfU8 (scanB32 crow ds D cnt hcnt i j (if par then 1 else 0)) =
        ExecF.scanB P dsF DF d i j par := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j par hkj
      unfold scanB32 ExecF.scanB
      by_cases hj : j < cnt
      · have hjDF : j < DF.size := by omega
        rw [dif_pos hj, dif_pos hjDF]
        by_cases hji : j = i
        · subst hji
          simp only [beq_self_eq_true, ↓reduceIte]
          exact ih (cnt - (j + 1)) (by omega) (j + 1) par rfl
        · have hji_f : (j == i) = false := beq_false_of_ne hji
          simp only [hji_f, Bool.false_eq_true, ↓reduceIte]
          have hjm : j < m := Nat.lt_of_lt_of_le hj hcnt
          set Dj := D.get j hjm
          set e := ds.get j hjm
          have hDj_eq : Dj.toNat = DF[j]'hjDF := by
            rw [hD_eq j hj]; exact (Array.getElem_eq_getD (h := hjDF) 0).symm
          have he_eq : e.val = dsF.getD j 0 := hds_eq j hj
          have hcov_e : (crow.get e.val e.isLt).toNat = P.covT.getD (dsF.getD j 0 * P.m + d) 0 := by
            rw [hPm, ← he_eq]; exact hcov e.val e.isLt
          set x32 := crow.get e.val e.isLt &&& Dj
          set xN := P.covT.getD (dsF.getD j 0 * P.m + d) 0 &&& DF[j]'hjDF
          have hx_eq : x32.toNat = xN := by simp only [x32, xN, UInt32.toNat_and, hcov_e, hDj_eq]
          by_cases hx0 : x32 = 0
          · have hxN0 : xN = 0 := by rw [← hx_eq, hx0]; rfl
            simp only [hx0, hxN0, beq_self_eq_true, ↓reduceIte]
            exact ih (cnt - (j + 1)) (by omega) (j + 1) par rfl
          · have hx0_u : (x32 == 0) = false := beq_false_of_ne hx0
            have hx0_n : (xN == 0) = false := beq_false_of_ne (fun h => hx0 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change x32.toNat = (0 : UInt32).toNat; rw [hx_eq, h]; rfl))))
            simp only [hx0_u, hx0_n, Bool.false_eq_true, ↓reduceIte]
            by_cases hxd : x32 = Dj
            · have hxNd : xN = DF[j]'hjDF := by rw [← hx_eq, hxd, hDj_eq]
              simp only [hxd, hxNd, beq_self_eq_true, ↓reduceIte]
              have hpar_xor : ((if par then (1 : UInt8) else 0) ^^^ 1) = (if (!par) then 1 else 0) := by
                cases par <;> rfl
              rw [hpar_xor]
              exact ih (cnt - (j + 1)) (by omega) (j + 1) (!par) rfl
            · have hxd_u : (x32 == Dj) = false := beq_false_of_ne hxd
              have hxd_n : (xN == DF[j]'hjDF) = false :=
                beq_false_of_ne (fun h => hxd (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change x32.toNat = Dj.toNat; rw [hx_eq, h, hDj_eq]))))
              simp only [hxd_u, hxd_n, Bool.false_eq_true, ↓reduceIte]
              rfl
      · have hjDF : ¬ j < DF.size := by omega
        rw [dif_neg hj, dif_neg hjDF]
        cases par <;> rfl
  intro j par
  exact hmeas (cnt - j) j par rfl

private lemma scanB32_p6_range {m : Nat} (crow : Vec UInt32 m) (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (cnt : Nat) (hcnt : cnt ≤ m) (i : Nat) :
    ∀ (j : Nat) (b : UInt8), (b = 0 ∨ b = 1) →
      scanB32 crow ds D cnt hcnt i j b = 0 ∨
      scanB32 crow ds D cnt hcnt i j b = 1 ∨
      scanB32 crow ds D cnt hcnt i j b = 2 := by
  have hm : ∀ k j (b : UInt8), cnt - j = k → (b = 0 ∨ b = 1) →
      scanB32 crow ds D cnt hcnt i j b = 0 ∨
      scanB32 crow ds D cnt hcnt i j b = 1 ∨
      scanB32 crow ds D cnt hcnt i j b = 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j b hkj hb
      unfold scanB32
      by_cases hj : j < cnt
      · rw [dif_pos hj]
        by_cases hji : (j == i) = true
        · rw [if_pos hji]; exact ih (cnt - (j + 1)) (by omega) (j + 1) b rfl hb
        · rw [if_neg hji]
          dsimp only
          split_ifs
          · exact ih (cnt - (j + 1)) (by omega) (j + 1) b rfl hb
          · exact ih (cnt - (j + 1)) (by omega) (j + 1) (b ^^^ 1) rfl (by rcases hb with rfl | rfl <;> decide)
          · right; right; rfl
      · rw [dif_neg hj]; rcases hb with rfl | rfl <;> simp
  intro j b hb
  exact hm (cnt - j) j b rfl hb

lemma anyDomZero_p6_sound {m : Nat} (D : Vec UInt32 m) (DF : Array Nat) (cnt : Nat) (hcnt : cnt ≤ m)
    (hDF_sz : DF.size = cnt)
    (hD_eq : ∀ (j : Nat) (hj : j < cnt), (D.get j (Nat.lt_of_lt_of_le hj hcnt)).toNat = DF.getD j 0) :
    ∀ j, anyDomZero D cnt hcnt j = true → DF.any (· == 0) = true := by
  have hm : ∀ k j, cnt - j = k → anyDomZero D cnt hcnt j = true → DF.any (· == 0) = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hkj hany
      unfold anyDomZero at hany
      by_cases hj : j < cnt
      · rw [dif_pos hj] at hany
        by_cases h0 : (D.get j (Nat.lt_of_lt_of_le hj hcnt) == 0) = true
        · have hjDF : j < DF.size := by omega
          rw [Array.any_eq_true]
          refine ⟨j, hjDF, ?_⟩
          have hget : DF[j]'hjDF = DF.getD j 0 := Array.getElem_eq_getD 0
          rw [hget, ← hD_eq j hj, beq_iff_eq.mp h0]; rfl
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hany
          exact ih (cnt - (j + 1)) (by omega) (j + 1) rfl hany
      · rw [dif_neg hj] at hany; exact absurd hany (by decide)
  intro j
  exact hm (cnt - j) j rfl

lemma nodupAndPairOK_p6_spec {m : Nat} (P : Pre) (avail : ByteArray)
    (srow : Vec UInt32 m) (locd : UInt32) (ds : Vec (Fin m) m)
    (d k : Nat) (hk : k ≤ m)
    (hpair : ∀ (a : Nat) (ha : a < m),
      ((locd &&& srow.get a ha) == 0) = (P.shared.getD (a * P.m + d) []).all (fun c => avail.get! c == 0)) :
    ∀ j, nodupAndPairOK srow locd ds d k hk j = true →
      ∀ (idx : Nat) (hidx : idx < k), j ≤ idx →
        let a := (ds.get idx (Nat.lt_of_lt_of_le hidx hk)).val
        a ≠ d ∧ (P.shared.getD (a * P.m + d) []).all (fun c => avail.get! c == 0) = true := by
  have hm : ∀ rem j, k - j = rem → nodupAndPairOK srow locd ds d k hk j = true →
      ∀ (idx : Nat) (hidx : idx < k), j ≤ idx →
        let a := (ds.get idx (Nat.lt_of_lt_of_le hidx hk)).val
        a ≠ d ∧ (P.shared.getD (a * P.m + d) []).all (fun c => avail.get! c == 0) = true := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | _ rem ih =>
      intro j hrem hokN idx hidx hjle
      unfold nodupAndPairOK at hokN
      have hjk : j < k := by omega
      rw [dif_pos hjk] at hokN
      set a := ds.get j (Nat.lt_of_lt_of_le hjk hk)
      by_cases had : (a.val == d) = true
      · rw [if_pos had] at hokN; exact absurd hokN (by decide)
      · rw [if_neg had] at hokN
        by_cases hsh : ((locd &&& srow.get a.val a.isLt) != 0) = true
        · rw [if_pos hsh] at hokN; exact absurd hokN (by decide)
        · rw [if_neg hsh] at hokN
          by_cases hjeq : j = idx
          · subst hjeq
            refine ⟨fun heq => had (beq_iff_eq.mpr heq), ?_⟩
            rw [← hpair a.val a.isLt]
            simp only [bne_iff_ne, ne_eq, not_not] at hsh
            exact beq_iff_eq.mpr hsh
          · exact ih (k - (j + 1)) (by omega) (j + 1) rfl hokN idx hidx (by omega)
  intro j
  exact hm (k - j) j rfl

/-! ## 2. Local list helpers for streaming append -/

private lemma notIn_app (a : Nat) (l1 l2 : List Nat) :
    notIn a (l1 ++ l2) = (notIn a l1 && notIn a l2) := by
  induction l1 with
  | nil => simp [notIn]
  | cons x xs ih => simp [notIn, ih, Bool.and_assoc]

private lemma nodupN_snoc (l : List Nat) (d : Nat) (hl : nodupN l = true) (hnd : ∀ a ∈ l, a ≠ d) :
    nodupN (l ++ [d]) = true := by
  induction l with
  | nil => simp [nodupN, notIn]
  | cons x xs ih =>
    simp only [nodupN, Bool.and_eq_true] at hl
    simp only [List.cons_append, nodupN, notIn_app, Bool.and_eq_true]
    refine ⟨⟨hl.1, ?_⟩, ih hl.2 (fun a ha => hnd a (List.mem_cons_of_mem _ ha))⟩
    have hxd : x ≠ d := hnd x (List.mem_cons_self ..)
    simp [notIn, bne_iff_ne, hxd]

private lemma pairOK_snoc (P : Pre) (avail : ByteArray) (a : Nat) (l : List Nat) (d : Nat)
    (hl : pairOK P avail a l = true)
    (had : (P.shared.getD (a * P.m + d) []).all (fun c => avail.get! c == 0) = true) :
    pairOK P avail a (l ++ [d]) = true := by
  induction l with
  | nil => simp only [List.nil_append, pairOK, had, Bool.and_self]
  | cons b bs ih =>
    simp only [pairOK, Bool.and_eq_true] at hl
    simp only [List.cons_append, pairOK, Bool.and_eq_true]
    exact ⟨hl.1, ih hl.2⟩

private lemma packP_snoc (P : Pre) (avail : ByteArray) (l : List Nat) (d : Nat)
    (hl : packP P avail l = true)
    (hpd : ∀ a ∈ l, (P.shared.getD (a * P.m + d) []).all (fun c => avail.get! c == 0) = true) :
    packP P avail (l ++ [d]) = true := by
  induction l with
  | nil => simp [packP, pairOK]
  | cons a as ih =>
    simp only [packP, Bool.and_eq_true] at hl
    simp only [List.cons_append, packP, Bool.and_eq_true]
    exact ⟨pairOK_snoc P avail a as d hl.1 (hpd a (List.mem_cons_self ..)),
           ih hl.2 (fun x hx => hpd x (List.mem_cons_of_mem _ hx))⟩

private lemma rdvsAcc_cons (data : ByteArray) (rem : Nat) {p p1 p2 d : Nat} {ds : List Nat}
    (h1 : rdvF data p = some (d, p1)) (ht : rdvsAcc data rem p1 [] = some (ds, p2)) :
    rdvsAcc data (rem + 1) p [] = some (d :: ds, p2) := by
  unfold rdvsAcc
  rw [h1]; dsimp only
  have hgen : ∀ (k q : Nat) (a1 a2 : List Nat) (res : List Nat) (q' : Nat),
      rdvsAcc data k q a1 = some (res, q') →
      rdvsAcc data k q (a1 ++ a2) = some (a2.reverse ++ res, q') := by
    intro k
    induction k with
    | zero =>
      intro q a1 a2 res q' h0
      simp only [rdvsAcc, Option.some.injEq, Prod.mk.injEq] at h0 ⊢
      rcases h0 with ⟨rfl, rfl⟩; simp [List.reverse_append]
    | succ k ih =>
      intro q a1 a2 res q' h0
      simp only [rdvsAcc] at h0 ⊢
      cases hr : rdvF data q with
      | none => simp [hr] at h0
      | some yq =>
        rcases yq with ⟨y, q2⟩; simp only [hr] at h0 ⊢
        exact ih q2 (y :: a1) a2 res q' h0
  simpa using hgen rem p1 [] [d] ds p2 ht

private lemma rdPairsAcc_cons' (data : ByteArray) (rem : Nat) {p p1 p2 d i p4 : Nat}
    {steps : List (Nat × Nat)}
    (h1 : rdvF data p = some (d, p1)) (h2 : rdvF data p1 = some (i, p2))
    (ht : rdPairsAcc data rem p2 [] = some (steps, p4)) :
    rdPairsAcc data (rem + 1) p [] = some ((d, i) :: steps, p4) := by
  unfold rdPairsAcc
  rw [h1]; dsimp only
  rw [h2]; dsimp only
  have hgen : ∀ (k q : Nat) (a1 a2 : List (Nat × Nat)) (res : List (Nat × Nat)) (q' : Nat),
      rdPairsAcc data k q a1 = some (res, q') →
      rdPairsAcc data k q (a1 ++ a2) = some (a2.reverse ++ res, q') := by
    intro k
    induction k with
    | zero =>
      intro q a1 a2 res q' h0
      simp only [rdPairsAcc, Option.some.injEq, Prod.mk.injEq] at h0 ⊢
      rcases h0 with ⟨rfl, rfl⟩; simp [List.reverse_append]
    | succ k ih =>
      intro q a1 a2 res q' h0
      simp only [rdPairsAcc] at h0 ⊢
      cases hr1 : rdvF data q with
      | none => simp [hr1] at h0
      | some aq =>
        rcases aq with ⟨a, q1⟩; simp only [hr1] at h0 ⊢
        cases hr2 : rdvF data q1 with
        | none => simp [hr2] at h0
        | some br =>
          rcases br with ⟨b, r⟩; simp only [hr2] at h0 ⊢
          exact ih r ((a, b) :: a1) a2 res q' h0
  simpa using hgen rem p2 [] [(d, i)] steps p4 ht

/-! ## 3. General `Vec`/`Fin` `'P'` leaf soundness (`checkPLoop_p6_sound`) -/

theorem checkPLoop_p6_sound {m n : Nat} (M : Mx) (hm : M.m = m) (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd avail : ByteArray) (hsz : data.size < 2147483648)
    (cnt : Nat) (hcnt : cnt ≤ m) (hcnt_pos : 0 < cnt) (p0 : UInt32)
    (dsBuf0 : Vec (Fin m) m) (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hpair : ∀ (a b : Nat) (ha : a < m) (hb : b < m),
      ((st.loc.get b hb &&& (P.sharedRow.get b hb).get a ha) == 0) =
      (P.fpre.shared.getD (a * m + b) []).all (fun c => avail.get! c == 0)) :
    let st' := checkPLoop P data cnt hcnt 0 p0 dsBuf0 st
    st'.ok = true →
    ∃ ds : List Nat,
      ExecF.rdvsAcc data cnt p0.toNat [] = some (ds, st'.pos.toNat) ∧
      st'.pos.toNat ≤ data.size ∧
      ds.length = cnt ∧
      ExecF.nodupN ds = true ∧
      ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
      ExecF.packP P.fpre avail ds = true ∧
      st' = { st with dsBuf := st'.dsBuf, pos := st'.pos } := by
  have hloop : ∀ (rem k : Nat) (p : UInt32) (dsBuf : Vec (Fin m) m) (pref : List Nat)
      (_hrem : cnt - k = rem) (hkc : k ≤ cnt),
      pref.length = k →
      (∀ (j : Nat) (hj : j < k), pref.getD j 0 = (dsBuf.get j (by omega)).val) →
      ExecF.nodupN pref = true →
      pref.all (fun d => decide (d < M.m) && synd.get! d == 1) = true →
      ExecF.packP P.fpre avail pref = true →
      ∀ st', st' = checkPLoop P data cnt hcnt k p dsBuf st → st'.ok = true →
      ∃ ds : List Nat,
        ExecF.rdvsAcc data rem p.toNat [] = some (ds, st'.pos.toNat) ∧
        (rem > 0 → st'.pos.toNat ≤ data.size) ∧
        (rem = 0 → st'.pos = p) ∧
        ds.length = rem ∧
        ExecF.nodupN (pref ++ ds) = true ∧
        (pref ++ ds).all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
        ExecF.packP P.fpre avail (pref ++ ds) = true ∧
        st' = { st with dsBuf := st'.dsBuf, pos := st'.pos } := by
    intro rem
    induction rem with
    | zero =>
      intro k p dsBuf pref hrem hkc hplen _ hnd hall hpk st' hst' _
      have hk_eq : ¬ k < cnt := by omega
      unfold checkPLoop at hst'
      rw [dif_neg hk_eq] at hst'
      subst hst'
      refine ⟨[], by simp [rdvsAcc], by omega, fun _ => rfl, rfl, ?_, ?_, ?_, rfl⟩
      · simpa using hnd
      · simpa using hall
      · simpa using hpk
    | succ rem ih =>
      intro k p dsBuf pref hrem hkc hplen hpref_eq hnd hall hpk st' hst' hok
      have hk_lt : k < cnt := by omega
      conv_lhs at hst' => rfl
      rw [show checkPLoop P data cnt hcnt k p dsBuf st = _ from by
            conv_lhs => unfold checkPLoop; rw [dif_pos hk_lt]] at hst'
      set r := rdv64 data p
      by_cases hr : r = rdvNone
      · rw [if_pos (beq_iff_eq.mpr hr)] at hst'; subst hst'; exact Bool.noConfusion hok
      · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'
        set du := rdvVal r; set p' := rdvPos r
        by_cases hd : du.toNat < m
        · rw [dif_pos hd] at hst'
          by_cases hsy : syndBit st.s0 st.s1 st.s2 du = true
          · rw [if_pos hsy] at hst'
            have hsynd_d : (synd.get! du.toNat == 1) = true := by rw [← hsynd du hd]; exact hsy
            set locd := st.loc.get du.toNat hd
            set srow := P.sharedRow.get du.toNat hd
            have hkm : k ≤ m := by omega
            by_cases hnp : nodupAndPairOK srow locd dsBuf du.toNat k hkm 0 = true
            · rw [if_pos hnp] at hst'
              have ⟨hrdv, hp'_le⟩ := rdv64_p6_sound_rdvF data p hsz hr
              have hnp_spec := nodupAndPairOK_p6_spec P.fpre avail srow locd dsBuf du.toNat k hkm
                (fun a ha => by rw [hPfm]; exact hpair a du.toNat ha hd) 0 hnp
              have hmem_idx : ∀ a ∈ pref, ∃ (j : Nat) (hj : j < k), a = (dsBuf.get j (by omega)).val := by
                intro a ha
                rcases List.getElem_of_mem ha with ⟨j, hj, rfl⟩
                refine ⟨j, by omega, ?_⟩
                have h1 := hpref_eq j (by omega)
                rw [List.getD_eq_getElem _ _ hj] at h1
                exact h1
              have hnd' : ExecF.nodupN (pref ++ [du.toNat]) = true := by
                apply nodupN_snoc pref du.toNat hnd
                intro a ha
                rcases hmem_idx a ha with ⟨j, hj, rfl⟩
                exact (hnp_spec j hj (Nat.zero_le _)).1
              have hall' : (pref ++ [du.toNat]).all (fun x => decide (x < M.m) && synd.get! x == 1) = true := by
                rw [List.all_append, hall]; simp [hm, hd, hsynd_d]
              have hpk' : ExecF.packP P.fpre avail (pref ++ [du.toNat]) = true := by
                apply packP_snoc P.fpre avail pref du.toNat hpk
                intro a ha
                rcases hmem_idx a ha with ⟨j, hj, rfl⟩
                exact (hnp_spec j hj (Nat.zero_le _)).2
              have hpref_eq' : ∀ (j : Nat) (hj : j < k + 1),
                  (pref ++ [du.toNat]).getD j 0 = ((dsBuf.set k ⟨du.toNat, hd⟩ (by omega)).get j (by omega)).val := by
                intro j hj
                rw [vec_set_get dsBuf k j ⟨du.toNat, hd⟩ (by omega) (by omega)]
                by_cases hkj : k = j
                · subst hkj; rw [if_pos rfl, List.getD_eq_getElem _ _ (by simp [hplen])]; simp [hplen]
                · rw [if_neg hkj, ← hpref_eq j (by omega)]
                  have hj_app : j < (pref ++ [du.toNat]).length := by simp [hplen]; omega
                  have hj_pr : j < pref.length := by omega
                  rw [List.getD_eq_getElem _ _ hj_app, List.getD_eq_getElem _ _ hj_pr]
                  exact List.getElem_append_left hj_pr
              have ⟨ds_t, hrd_t, hpos_gt, hpos_z, hlen_t, hnd_t, hall_t, hpk_t, hst_eq⟩ :=
                ih (k + 1) p' (dsBuf.set k ⟨du.toNat, hd⟩ (by omega)) (pref ++ [du.toNat])
                  (by omega) (by omega) (by simp [hplen]) hpref_eq' hnd' hall' hpk' st' hst' hok
              refine ⟨du.toNat :: ds_t, rdvsAcc_cons data rem hrdv hrd_t, ?_, by omega,
                      by simp [hlen_t], by simpa [List.append_assoc] using hnd_t,
                      by simpa [List.append_assoc] using hall_t,
                      by simpa [List.append_assoc] using hpk_t, hst_eq⟩
              intro _
              cases rem with
              | zero => rw [hpos_z rfl]; exact hp'_le
              | succ _ => exact hpos_gt (by omega)
            · rw [if_neg hnp] at hst'; subst hst'; exact Bool.noConfusion hok
          · rw [if_neg hsy] at hst'; subst hst'; exact Bool.noConfusion hok
        · rw [dif_neg hd] at hst'; subst hst'; exact Bool.noConfusion hok
  intro st' hok
  have ⟨ds, hrd, hpos_gt, _, hlen, hnd, hall, hpk, hst_eq⟩ :=
    hloop cnt 0 p0 dsBuf0 [] (by simp) (Nat.zero_le _) rfl (by intro j hj; omega)
      (by simp [nodupN]) (by simp) (by simp [packP]) st' rfl hok
  exact ⟨ds, hrd, hpos_gt hcnt_pos, hlen, hnd, hall, hpk, hst_eq⟩

/-! ## 4. General `Vec`/`Fin` `'S'` leaf soundness (`checkSSteps_p6_sound` & `checkSReadDs_p6_sound`) -/

set_option maxHeartbeats 400000 in
theorem checkSSteps_p6_sound {m n : Nat} (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd : ByteArray) (hsz : data.size < 2147483648)
    (cnt : Nat) (hcnt : cnt ≤ m)
    (dsBuf : Vec (Fin m) m) (dsF : Array Nat) (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hcov : ∀ (d e : Nat) (hd : d < m) (he : e < m),
      ((P.covRow.get d hd).get e he).toNat = P.fpre.covT.getD (e * m + d) 0)
    (hds_eq : ∀ (j : Nat) (hj : j < cnt), (dsBuf.get j (Nat.lt_of_lt_of_le hj hcnt)).val = dsF.getD j 0) :
    ∀ (rem : Nat) (p : UInt32) (domBuf : Vec UInt32 m) (DF : Array Nat),
      DF.size = cnt →
      (∀ (j : Nat) (hj : j < cnt), (domBuf.get j (Nat.lt_of_lt_of_le hj hcnt)).toNat = DF.getD j 0) →
      ∀ st', st' = checkSSteps P data cnt hcnt rem p dsBuf domBuf st → st'.ok = true →
      ∃ (steps : List (Nat × Nat)) (td pEnd : Nat) (D' : Array Nat),
        ExecF.rdPairsAcc data rem p.toNat [] = some (steps, pEnd) ∧
        ExecF.rdvF data pEnd = some (td, st'.pos.toNat) ∧
        st'.pos.toNat ≤ data.size ∧
        td < m ∧
        steps.all (fun s => decide (s.1 < m)) = true ∧
        ExecF.stepsB P.fpre synd dsF steps DF = some D' ∧
        (D'.any (· == 0) || ExecF.termB P.fpre synd dsF D' td) = true ∧
        st' = { st with dsBuf := st'.dsBuf, domBuf := st'.domBuf, pos := st'.pos, ok := true } := by
  intro rem
  induction rem with
  | zero =>
    intro p domBuf DF hDF_sz hD_eq st' hst' hok
    rw [checkSSteps.eq_1] at hst'
    set rtd := rdv64 data p
    by_cases hr : rtd = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'; subst hst'; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'
      set tdu := rdvVal rtd; set p5 := rdvPos rtd
      by_cases htd : tdu.toNat < m
      · rw [dif_pos htd] at hst'
        have ⟨hrdv, hp5_le⟩ := rdv64_p6_sound_rdvF data p hsz hr
        by_cases hz : anyDomZero domBuf cnt hcnt 0 = true
        · rw [if_pos hz] at hst'; subst hst'
          have hany := anyDomZero_p6_sound domBuf DF cnt hcnt hDF_sz hD_eq 0 hz
          have hstok : st.ok = true := hok
          refine ⟨[], tdu.toNat, p.toNat, DF, by simp [rdPairsAcc], hrdv, hp5_le, htd, by simp,
                 by simp [stepsB], by simp [hany], ?_⟩
          simp [hstok]
        · rw [if_neg hz] at hst'
          set crow := P.covRow.get tdu.toNat htd
          set par := scanB32 crow dsBuf domBuf cnt hcnt cnt 0 0
          have hok_eq : (par != 2 && (par != if syndBit st.s0 st.s1 st.s2 tdu then 1 else 0)) = true := by
            rw [hst'] at hok; exact hok
          have hok' := hok_eq
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok'
          have hscan := scanB32_p6_eq P.fpre hPfm crow dsBuf domBuf dsF DF tdu.toNat cnt cnt hcnt hDF_sz
            (fun e he => hcov tdu.toNat e htd he) hds_eq hD_eq 0 false
          simp only [Bool.false_eq_true, ↓reduceIte] at hscan
          have hterm : ExecF.termB P.fpre synd dsF DF tdu.toNat = true := by
            unfold ExecF.termB
            rw [hDF_sz, ← hscan]
            have hsy := hsynd tdu htd
            rcases scanB32_p6_range crow dsBuf domBuf cnt hcnt cnt 0 0 (Or.inl rfl) with h0 | h1 | h2
            · have h0' : par = 0 := h0
              change (match optBoolOfU8 par with | none => false | some p => p != (synd.get! tdu.toNat == 1)) = true
              rw [h0'] at hok' ⊢; simp only [optBoolOfU8]; cases hs : (synd.get! tdu.toNat == 1) <;> simp_all
            · have h1' : par = 1 := h1
              change (match optBoolOfU8 par with | none => false | some p => p != (synd.get! tdu.toNat == 1)) = true
              rw [h1'] at hok' ⊢; simp only [optBoolOfU8]; cases hs : (synd.get! tdu.toNat == 1) <;> simp_all
            · exact absurd h2 hok'.1
          have hst_final : st' = { st with dsBuf := dsBuf, domBuf := domBuf, pos := p5, ok := true } := by
            rw [hst']; dsimp only; exact congrArg (fun b => { st with dsBuf := dsBuf, domBuf := domBuf, pos := p5, ok := b }) hok_eq
          rw [hst_final]
          exact ⟨[], tdu.toNat, p.toNat, DF, by simp [rdPairsAcc], hrdv, hp5_le, htd, by simp,
                 by simp [stepsB], by simp [hterm], rfl⟩
      · rw [dif_neg htd] at hst'; subst hst'; exact Bool.noConfusion hok
  | succ rem ih =>
    intro p domBuf DF hDF_sz hD_eq st' hst' hok
    rw [checkSSteps.eq_2] at hst'
    by_cases hr1 : rdv64 data p = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr1)] at hst'; subst hst'; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr1]; decide)] at hst'
      let du := rdvVal (rdv64 data p)
      let p1 := rdvPos (rdv64 data p)
      dsimp only at hst'
      by_cases hr2 : rdv64 data p1 = rdvNone
      · rw [if_pos (beq_iff_eq.mpr hr2)] at hst'; subst hst'; exact Bool.noConfusion hok
      · rw [if_neg (by rw [beq_false_of_ne hr2]; decide)] at hst'
        let iu := rdvVal (rdv64 data p1)
        let p2 := rdvPos (rdv64 data p1)
        by_cases hd : du.toNat < m
        · rw [dif_pos hd] at hst'
          by_cases hi : iu.toNat < cnt
          · rw [dif_pos hi] at hst'
            set crow := P.covRow.get du.toNat hd
            set par := scanB32 crow dsBuf domBuf cnt hcnt iu.toNat 0 0
            by_cases hp2 : (par == 2) = true
            · rw [if_pos hp2] at hst'; subst hst'; exact Bool.noConfusion hok
            · rw [if_neg hp2] at hst'
              have hpar_ne2 : par ≠ 2 := fun h => hp2 (beq_iff_eq.mpr h)
              have hscan := scanB32_p6_eq P.fpre hPfm crow dsBuf domBuf dsF DF du.toNat cnt iu.toNat hcnt hDF_sz
                (fun e he => hcov du.toNat e hd he) hds_eq hD_eq 0 false
              simp only [Bool.false_eq_true, ↓reduceIte] at hscan
              have hpar_cases : par = 0 ∨ par = 1 := by
                rcases scanB32_p6_range crow dsBuf domBuf cnt hcnt iu.toNat 0 0 (Or.inl rfl) with h0 | h1 | h2
                · exact Or.inl h0
                · exact Or.inr h1
                · exact absurd h2 hpar_ne2
              have him : iu.toNat < m := Nat.lt_of_lt_of_le hi hcnt
              set tgt : UInt8 := if syndBit st.s0 st.s1 st.s2 du then 1 else 0
              set Di := domBuf.get iu.toNat him
              set ei := dsBuf.get iu.toNat him
              set cv := crow.get ei.val ei.isLt &&& Di
              set newD := if tgt != par then cv else Di ^^^ cv
              set parB : Bool := (par == 1)
              have hscan_some : ExecF.scanB P.fpre dsF DF du.toNat iu.toNat 0 false = some parB := by
                rw [← hscan]; change optBoolOfU8 par = some parB
                rcases hpar_cases with h0 | h1
                · simp [h0, parB, optBoolOfU8]
                · simp [h1, parB, optBoolOfU8]
              have hei_eq : ei.val = dsF.getD iu.toNat 0 := hds_eq iu.toNat hi
              have hDi_eq : Di.toNat = DF.getD iu.toNat 0 := hD_eq iu.toNat hi
              have hcov_ei : (crow.get ei.val ei.isLt).toNat = P.fpre.covT.getD (dsF.getD iu.toNat 0 * P.fpre.m + du.toNat) 0 := by
                rw [hPfm, ← hei_eq]; exact hcov du.toNat ei.val hd ei.isLt
              have hcv_eq : cv.toNat = P.fpre.covT.getD (dsF.getD iu.toNat 0 * P.fpre.m + du.toNat) 0 &&& DF.getD iu.toNat 0 := by
                simp only [cv, UInt32.toNat_and, hcov_ei, hDi_eq]
              have hsy := hsynd du hd
              have hnewD_eq : newD.toNat =
                  (if (synd.get! du.toNat == 1) != parB then
                    P.fpre.covT.getD (dsF.getD iu.toNat 0 * P.fpre.m + du.toNat) 0 &&& DF.getD iu.toNat 0
                  else
                    DF.getD iu.toNat 0 ^^^ (P.fpre.covT.getD (dsF.getD iu.toNat 0 * P.fpre.m + du.toNat) 0 &&& DF.getD iu.toNat 0)) := by
                have hcond_eq : (tgt != par) = ((synd.get! du.toNat == 1) != parB) := by
                  rcases hpar_cases with h0 | h1
                  · simp only [tgt, parB, h0, hsy]; cases (synd.get! du.toNat == 1) <;> rfl
                  · simp only [tgt, parB, h1, hsy]; cases (synd.get! du.toNat == 1) <;> rfl
                simp only [newD, hcond_eq]
                split_ifs
                · exact hcv_eq
                · rw [UInt32.toNat_xor, hDi_eq, hcv_eq]
              set DF1 := DF.set! iu.toNat newD.toNat
              have hstepB : ExecF.stepB P.fpre synd dsF DF (du.toNat, iu.toNat) = some DF1 := by
                unfold ExecF.stepB
                simp only [hDF_sz, hi, ↓reduceIte, hscan_some, DF1, hnewD_eq]
              have hDF1_sz : DF1.size = cnt := by simp [DF1, hDF_sz]
              have hD1_eq : ∀ (j : Nat) (hj : j < cnt),
                  ((domBuf.set iu.toNat newD him).get j (Nat.lt_of_lt_of_le hj hcnt)).toNat = DF1.getD j 0 := by
                intro j hj
                rw [vec_set_get domBuf iu.toNat j newD him (Nat.lt_of_lt_of_le hj hcnt)]
                have hget : DF1.getD j 0 = if iu.toNat = j then newD.toNat else DF.getD j 0 := by
                  have hsz1 : DF1.size = DF.size := by simp [DF1]
                  rw [show DF1.getD j 0 = DF1[j]'(by omega) from (Array.getElem_eq_getD (h := by omega) 0).symm]
                  rw [show DF.getD j 0 = DF[j]'(by omega) from (Array.getElem_eq_getD (h := by omega) 0).symm]
                  simp only [DF1, Array.set!_eq_setIfInBounds, Array.setIfInBounds, show iu.toNat < DF.size by omega,
                             ↓reduceDIte, Array.getElem_set]
                rw [hget]
                split_ifs
                · rfl
                · exact hD_eq j hj
              have ⟨hrdv1, _⟩ := rdv64_p6_sound_rdvF data p hsz hr1
              have ⟨hrdv2, _⟩ := rdv64_p6_sound_rdvF data p1 hsz hr2
              have ⟨steps_t, td, pEnd, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ :=
                ih p2 (domBuf.set iu.toNat newD him) DF1 hDF1_sz hD1_eq st' hst' hok
              refine ⟨(du.toNat, iu.toNat) :: steps_t, td, pEnd, D', rdPairsAcc_cons' data rem hrdv1 hrdv2 hrdp_t,
                      hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
              simp only [ExecF.stepsB, hstepB, hsteps_t]
          · rw [dif_neg hi] at hst'; subst hst'; exact Bool.noConfusion hok
        · rw [dif_neg hd] at hst'; subst hst'; exact Bool.noConfusion hok

theorem checkSReadDs_p6_sound {m n : Nat} (M : Mx) (hm : M.m = m) (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd avail : ByteArray) (hsz : data.size < 2147483648)
    (cnt : Nat) (hcnt : cnt ≤ m) (p0 : UInt32)
    (dsBuf0 : Vec (Fin m) m) (domBuf0 : Vec UInt32 m) (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hloc : ∀ (d : Nat) (hd : d < m), (st.loc.get d hd).toNat = availMask avail (M.touch.getD d []) 1 0)
    (hpair : ∀ (a b : Nat) (ha : a < m) (hb : b < m),
      ((st.loc.get b hb &&& (P.sharedRow.get b hb).get a ha) == 0) =
      (P.fpre.shared.getD (a * m + b) []).all (fun c => avail.get! c == 0))
    (hcov : ∀ (d e : Nat) (hd : d < m) (he : e < m),
      ((P.covRow.get d hd).get e he).toNat = P.fpre.covT.getD (e * m + d) 0) :
    let st' := checkSReadDs P data cnt hcnt 0 p0 dsBuf0 domBuf0 st
    st'.ok = true →
    ∃ (ds : List Nat) (ns : Nat) (steps : List (Nat × Nat)) (td p2 p3 pEnd : Nat),
      ExecF.rdvsAcc data cnt p0.toNat [] = some (ds, p2) ∧
      ExecF.rdvF data p2 = some (ns, p3) ∧
      ExecF.rdPairsAcc data ns p3 [] = some (steps, pEnd) ∧
      ExecF.rdvF data pEnd = some (td, st'.pos.toNat) ∧
      st'.pos.toNat ≤ data.size ∧
      ds.length = cnt ∧
      ExecF.nodupN ds = true ∧
      ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
      ExecF.packP P.fpre avail ds = true ∧
      (∀ (st_ref : St1), st_ref.avail = avail → st_ref.synd = synd →
        ExecF.wipeB P.fpre M st_ref ds steps td = true) ∧
      st' = { st with dsBuf := st'.dsBuf, domBuf := st'.domBuf, pos := st'.pos, ok := true } := by
  have hloop : ∀ (rem k : Nat) (p : UInt32) (dsBuf : Vec (Fin m) m) (domBuf : Vec UInt32 m) (pref : List Nat)
      (_hrem : cnt - k = rem) (hkc : k ≤ cnt),
      pref.length = k →
      (∀ (j : Nat) (hj : j < k), pref.getD j 0 = (dsBuf.get j (by omega)).val) →
      (∀ (j : Nat) (hj : j < k), (domBuf.get j (by omega)).toNat = availMask avail (M.touch.getD (pref.getD j 0) []) 1 0) →
      ExecF.nodupN pref = true →
      pref.all (fun d => decide (d < M.m) && synd.get! d == 1) = true →
      ExecF.packP P.fpre avail pref = true →
      ∀ st', st' = checkSReadDs P data cnt hcnt k p dsBuf domBuf st → st'.ok = true →
      ∃ (ds : List Nat) (ns : Nat) (steps : List (Nat × Nat)) (td p2 p3 pEnd : Nat),
        ExecF.rdvsAcc data rem p.toNat [] = some (ds, p2) ∧
        ExecF.rdvF data p2 = some (ns, p3) ∧
        ExecF.rdPairsAcc data ns p3 [] = some (steps, pEnd) ∧
        ExecF.rdvF data pEnd = some (td, st'.pos.toNat) ∧
        st'.pos.toNat ≤ data.size ∧
        ds.length = rem ∧
        ExecF.nodupN (pref ++ ds) = true ∧
        (pref ++ ds).all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
        ExecF.packP P.fpre avail (pref ++ ds) = true ∧
        (∀ (st_ref : St1), st_ref.avail = avail → st_ref.synd = synd →
          ExecF.wipeB P.fpre M st_ref (pref ++ ds) steps td = true) ∧
        st' = { st with dsBuf := st'.dsBuf, domBuf := st'.domBuf, pos := st'.pos, ok := true } := by
    intro rem
    induction rem with
    | zero =>
      intro k p dsBuf domBuf pref hrem hkc hplen hpref_eq hdom_eq hnd hall hpk st' hst' hok
      have hk_eq : ¬ k < cnt := by omega
      have hk_val : k = cnt := by omega
      unfold checkSReadDs at hst'
      rw [dif_neg hk_eq] at hst'
      set rns := rdv64 data p
      by_cases hrns : rns = rdvNone
      · rw [if_pos (beq_iff_eq.mpr hrns)] at hst'; subst hst'; exact Bool.noConfusion hok
      · rw [if_neg (by rw [beq_false_of_ne hrns]; decide)] at hst'
        set ns := (rdvVal rns).toNat; set p3 := rdvPos rns
        have ⟨hrdv_ns, _⟩ := rdv64_p6_sound_rdvF data p hsz hrns
        set dsF := pref.toArray
        set D0 := dsF.map (fun e => availMask avail (M.touch.getD e []) 1 0)
        have hdsF_sz : dsF.size = cnt := by simp [dsF, hplen, hk_val]
        have hD0_sz : D0.size = cnt := by simp [D0, hdsF_sz]
        have hds_eq : ∀ (j : Nat) (hj : j < cnt), (dsBuf.get j (Nat.lt_of_lt_of_le hj hcnt)).val = dsF.getD j 0 := by
          intro j hj
          have h1 : dsF.getD j 0 = pref.getD j 0 := by
            rw [show dsF.getD j 0 = dsF[j]'(by omega) from (Array.getElem_eq_getD (h := by omega) 0).symm]
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact List.getElem_toArray (by simpa [dsF] using (show j < dsF.size by omega))
          rw [h1, hpref_eq j (by omega)]
        have hD_eq : ∀ (j : Nat) (hj : j < cnt), (domBuf.get j (Nat.lt_of_lt_of_le hj hcnt)).toNat = D0.getD j 0 := by
          intro j hj
          rw [hdom_eq j (by omega)]
          have hj_ds : j < dsF.size := by omega
          have hgetD0 : D0.getD j 0 = D0[j]'(by simp [D0, hj_ds]) := (Array.getElem_eq_getD (h := by simp [D0, hj_ds]) 0).symm
          rw [hgetD0]
          have hmap : D0[j]'(by simp [D0, hj_ds]) = availMask avail (M.touch.getD (dsF[j]'hj_ds) []) 1 0 := Array.getElem_map ..
          rw [hmap]
          have hdsj : dsF[j]'hj_ds = pref.getD j 0 := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact List.getElem_toArray (by simpa [dsF] using hj_ds)
          rw [hdsj]
        have ⟨steps, td, pEnd, D', hrdp, hrdtd, hp_le, htd_lt, hsteps_all, hstepsB, hterm, hst_eq⟩ :=
          checkSSteps_p6_sound P hPfm data synd hsz cnt hcnt dsBuf dsF st hsynd hcov hds_eq
            ns p3 domBuf D0 hD0_sz hD_eq st' hst' hok
        refine ⟨[], ns, steps, td, p.toNat, p3.toNat, pEnd, by simp [rdvsAcc], hrdv_ns, hrdp, hrdtd, hp_le, rfl,
                by simpa using hnd, by simpa using hall, by simpa using hpk, ?_, hst_eq⟩
        intro st_ref hst_av hst_sy
        simp only [List.append_nil]
        unfold ExecF.wipeB
        simp only [hPfm, htd_lt, decide_true, Bool.true_and, hsteps_all, hst_av, hst_sy]
        change (match ExecF.stepsB P.fpre synd dsF steps D0 with
                | none => false
                | some D => D.any (· == 0) || ExecF.termB P.fpre synd dsF D td) = true
        rw [hstepsB]
        exact hterm
    | succ rem ih =>
      intro k p dsBuf domBuf pref hrem hkc hplen hpref_eq hdom_eq hnd hall hpk st' hst' hok
      have hk_lt : k < cnt := by omega
      rw [show checkSReadDs P data cnt hcnt k p dsBuf domBuf st = _ from by
            conv_lhs => unfold checkSReadDs; rw [dif_pos hk_lt]] at hst'
      set r := rdv64 data p
      by_cases hr : r = rdvNone
      · rw [if_pos (beq_iff_eq.mpr hr)] at hst'; subst hst'; exact Bool.noConfusion hok
      · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'
        set du := rdvVal r; set p' := rdvPos r
        by_cases hd : du.toNat < m
        · rw [dif_pos hd] at hst'
          by_cases hsy : syndBit st.s0 st.s1 st.s2 du = true
          · rw [if_pos hsy] at hst'
            have hsynd_d : (synd.get! du.toNat == 1) = true := by rw [← hsynd du hd]; exact hsy
            set locd := st.loc.get du.toNat hd
            set srow := P.sharedRow.get du.toNat hd
            have hkm : k ≤ m := by omega
            by_cases hnp : nodupAndPairOK srow locd dsBuf du.toNat k hkm 0 = true
            · rw [if_pos hnp] at hst'
              have ⟨hrdv, _⟩ := rdv64_p6_sound_rdvF data p hsz hr
              have hnp_spec := nodupAndPairOK_p6_spec P.fpre avail srow locd dsBuf du.toNat k hkm
                (fun a ha => by rw [hPfm]; exact hpair a du.toNat ha hd) 0 hnp
              have hmem_idx : ∀ a ∈ pref, ∃ (j : Nat) (hj : j < k), a = (dsBuf.get j (by omega)).val := by
                intro a ha
                rcases List.getElem_of_mem ha with ⟨j, hj, rfl⟩
                refine ⟨j, by omega, ?_⟩
                have h1 := hpref_eq j (by omega)
                rw [List.getD_eq_getElem _ _ hj] at h1
                exact h1
              have hnd' : ExecF.nodupN (pref ++ [du.toNat]) = true := by
                apply nodupN_snoc pref du.toNat hnd
                intro a ha; rcases hmem_idx a ha with ⟨j, hj, rfl⟩; exact (hnp_spec j hj (Nat.zero_le _)).1
              have hall' : (pref ++ [du.toNat]).all (fun x => decide (x < M.m) && synd.get! x == 1) = true := by
                rw [List.all_append, hall]; simp [hm, hd, hsynd_d]
              have hpk' : ExecF.packP P.fpre avail (pref ++ [du.toNat]) = true := by
                apply packP_snoc P.fpre avail pref du.toNat hpk
                intro a ha; rcases hmem_idx a ha with ⟨j, hj, rfl⟩; exact (hnp_spec j hj (Nat.zero_le _)).2
              have hpref_eq' : ∀ (j : Nat) (hj : j < k + 1),
                  (pref ++ [du.toNat]).getD j 0 = ((dsBuf.set k ⟨du.toNat, hd⟩ (by omega)).get j (by omega)).val := by
                intro j hj
                rw [vec_set_get dsBuf k j ⟨du.toNat, hd⟩ (by omega) (by omega)]
                by_cases hkj : k = j
                · subst hkj; rw [if_pos rfl, List.getD_eq_getElem _ _ (by simp [hplen])]; simp [hplen]
                · rw [if_neg hkj, ← hpref_eq j (by omega)]
                  have hj_app : j < (pref ++ [du.toNat]).length := by simp [hplen]; omega
                  have hj_pr : j < pref.length := by omega
                  rw [List.getD_eq_getElem _ _ hj_app, List.getD_eq_getElem _ _ hj_pr]
                  exact List.getElem_append_left hj_pr
              have hdom_eq' : ∀ (j : Nat) (hj : j < k + 1),
                  ((domBuf.set k locd (by omega)).get j (by omega)).toNat =
                  availMask avail (M.touch.getD ((pref ++ [du.toNat]).getD j 0) []) 1 0 := by
                intro j hj
                rw [vec_set_get domBuf k j locd (by omega) (by omega)]
                by_cases hkj : k = j
                · subst hkj
                  rw [if_pos rfl, List.getD_eq_getElem _ _ (by simp [hplen])]
                  rw [List.getElem_append_right (by omega)]
                  simp only [hplen, Nat.sub_self, List.getElem_cons_zero]
                  exact hloc du.toNat hd
                · rw [if_neg hkj, hdom_eq j (by omega)]
                  congr 2
                  have hj_app : j < (pref ++ [du.toNat]).length := by simp [hplen]; omega
                  have hj_pr : j < pref.length := by omega
                  rw [List.getD_eq_getElem _ _ hj_app, List.getD_eq_getElem _ _ hj_pr]
                  exact (List.getElem_append_left hj_pr).symm
              have ⟨ds_t, ns, steps, td, p2, p3, pEnd, hrd_t, hrd_ns, hrdp, hrdtd, hp_le, hlen_t,
                    hnd_t, hall_t, hpk_t, hwipe_t, hst_eq⟩ :=
                ih (k + 1) p' (dsBuf.set k ⟨du.toNat, hd⟩ (by omega)) (domBuf.set k locd (by omega))
                  (pref ++ [du.toNat]) (by omega) (by omega) (by simp [hplen]) hpref_eq' hdom_eq'
                  hnd' hall' hpk' st' hst' hok
              refine ⟨du.toNat :: ds_t, ns, steps, td, p2, p3, pEnd, rdvsAcc_cons data rem hrdv hrd_t,
                      hrd_ns, hrdp, hrdtd, hp_le, by simp [hlen_t],
                      by simpa [List.append_assoc] using hnd_t,
                      by simpa [List.append_assoc] using hall_t,
                      by simpa [List.append_assoc] using hpk_t,
                      fun st_ref h1 h2 => by simpa [List.append_assoc] using hwipe_t st_ref h1 h2, hst_eq⟩
            · rw [if_neg hnp] at hst'; subst hst'; exact Bool.noConfusion hok
          · rw [if_neg hsy] at hst'; subst hst'; exact Bool.noConfusion hok
        · rw [dif_neg hd] at hst'; subst hst'; exact Bool.noConfusion hok
  intro st' hok
  have hih := hloop cnt 0 p0 dsBuf0 domBuf0 [] (by simp) (Nat.zero_le _) rfl
    (by intro j hj; omega) (by intro j hj; omega) (by simp [nodupN]) (by simp) (by simp [packP]) st' rfl hok
  simpa using hih

#print axioms checkPLoop_p6_sound
#print axioms checkSReadDs_p6_sound
end CDCert.TwoLevel.ExecP6
