/-
TwoLevel/FastP2Leaf.lean — Machine-checked soundness of the P2 leaf checks (`scanB32`, `anyDomZero`,
`nodupAndPairOK`, `checkPLoop`, `checkSSteps`, `checkSReadDs`) against frozen `ExecF` (`packP`, `wipeB`).
Pure total safe Lean, 0 sorry, standard axioms only.
-/
import TwoLevel.ExecFastP2
import TwoLevel.FastP2Dec
import Mathlib.Tactic

namespace CDCert.TwoLevel.ExecP2
open CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF

/-! ## 1. Precomputed table bounds (`PreP2`) -/

lemma pmask_lt_pow (p : Nat → Bool) : ∀ (L : List Nat), pmask p L < 2 ^ L.length
  | [] => by simp [pmask]
  | c :: cs => by
    have ih := pmask_lt_pow p cs
    simp only [pmask, List.length_cons, Nat.pow_succ]
    split <;> omega

lemma len_touch_le_max' (M : Mx) (d : Nat) : (M.touch.getD d []).length ≤ maxTouchLen M.touch := by
  unfold maxTouchLen
  by_cases hd : d < M.touch.size
  · have hget : M.touch.getD d [] = M.touch[d] := by simp [Array.getD, hd]
    rw [hget]
    have hmem : M.touch[d] ∈ M.touch.toList := Array.getElem_mem_toList hd
    have hfold : ∀ (l : List (List Nat)) (a : Nat),
        a ≤ l.foldl (fun acc x => max acc x.length) a ∧
        ∀ x ∈ l, x.length ≤ l.foldl (fun acc x => max acc x.length) a := by
      intro l
      induction l with
      | nil => intro a; exact ⟨le_refl a, by simp⟩
      | cons x xs ih =>
        intro a
        refine ⟨le_trans (le_max_left a x.length) (ih (max a x.length)).1, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_trans (le_max_right a y.length) (ih (max a y.length)).1
        · exact (ih (max a x.length)).2 y hy'
    rw [← Array.foldl_toList]
    exact (hfold M.touch.toList 0).2 _ hmem
  · simp [Array.getD, hd]

lemma mkPreP2_ok32_props (M : Mx) (hok : (mkPreP2 M).ok32 = true) :
    maxTouchLen M.touch ≤ 32 ∧ M.m < 65536 ∧ (mkPreP2 M).m.toNat = M.m ∧ (mkPreP2 M).fpre = mkPre M := by
  unfold mkPreP2 at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨hok.1, hok.2, ?_, rfl⟩
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

lemma mkPreP2_covT32_eq (M : Mx) (hok : (mkPreP2 M).ok32 = true) (e d : Nat) (he : e < M.m) (hd : d < M.m) :
    ((mkPreP2 M).covT32.getD (e * M.m + d) 0).toNat = (mkPre M).covT.getD (e * M.m + d) 0 := by
  have ⟨hmax, _, _, _⟩ := mkPreP2_ok32_props M hok
  have hidx : e * M.m + d < M.m * M.m := by nlinarith
  have hcov_sz : (mkPre M).covT.size = M.m * M.m := by simp [mkPre]
  have hget32 : (mkPreP2 M).covT32.getD (e * M.m + d) 0 =
      ((mkPre M).covT.getD (e * M.m + d) 0).toUInt32 := by
    have h1 : (mkPreP2 M).covT32 = (mkPre M).covT.map (fun x => x.toUInt32) := rfl
    rw [h1]
    have hsz1 : ((mkPre M).covT.map (fun x => x.toUInt32)).size = M.m * M.m := by simp [hcov_sz]
    rw [show ((mkPre M).covT.map (fun x => x.toUInt32)).getD (e * M.m + d) 0 =
            ((mkPre M).covT.map (fun x => x.toUInt32))[e * M.m + d]'(by omega) from
            (Array.getElem_eq_getD (h := by omega) 0).symm]
    rw [show (mkPre M).covT.getD (e * M.m + d) 0 = (mkPre M).covT[e * M.m + d]'(by omega) from
            (Array.getElem_eq_getD (h := by omega) 0).symm]
    exact Array.getElem_map ..
  rw [hget32]
  have hval_lt : (mkPre M).covT.getD (e * M.m + d) 0 < 2 ^ 32 := by
    rw [show (mkPre M).covT.getD (e * M.m + d) 0 = (mkPre M).covT[e * M.m + d]'(by omega) from
            (Array.getElem_eq_getD (h := by omega) 0).symm]
    unfold mkPre
    dsimp only
    rw [Array.getElem_ofFn]
    have hdiv : (e * M.m + d) / M.m = e := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
    rw [hdiv]
    calc pmask _ (M.touch.getD e [])
        < 2 ^ (M.touch.getD e []).length := pmask_lt_pow _ _
      _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (le_trans (len_touch_le_max' M e) hmax)
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt hval_lt

private lemma idx_u32_toNat (M : Mx) (P : PreP2) (hm_lt : M.m < 65536) (hPm : P.m.toNat = M.m)
    (a d : UInt32) (ha : a.toNat < M.m) (hd : d.toNat < M.m) :
    (a * P.m + d).toNat = a.toNat * M.m + d.toNat := by
  have hmul : (a * P.m).toNat = a.toNat * M.m := by
    rw [UInt32.toNat_mul, hPm]
    exact Nat.mod_eq_of_lt (by nlinarith)
  rw [UInt32.toNat_add, hmul]
  exact Nat.mod_eq_of_lt (by nlinarith)

/-! ## 2. `scanB32` ↔ `ExecF.scanB` and `anyDomZero` ↔ `Array.any` -/

def optBoolOfU8 : UInt8 → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

lemma scanB32_eq (M : Mx) (P : PreP2) (hP : P = mkPreP2 M) (hok : P.ok32 = true)
    (ds : Array UInt32) (D : Array UInt32) (dsF : Array Nat) (DF : Array Nat)
    (n d i : UInt32) (hd : d.toNat < M.m)
    (hDF_sz : DF.size = n.toNat)
    (hds_eq : ∀ j, j < n.toNat → (ds.getD j 0).toNat = dsF.getD j 0 ∧ dsF.getD j 0 < M.m)
    (hD_eq : ∀ j, j < n.toNat → (D.getD j 0).toNat = DF.getD j 0) :
    ∀ (j : UInt32) (par : Bool),
      optBoolOfU8 (scanB32 P ds D n d i j (if par then 1 else 0)) =
        ExecF.scanB P.fpre dsF DF d.toNat i.toNat j.toNat par := by
  have hok' : (mkPreP2 M).ok32 = true := hP ▸ hok
  have ⟨_, hm_lt, hPm, hPf⟩ := mkPreP2_ok32_props M hok'
  rw [← hP] at hPm hPf
  intro j
  have hmeas : ∀ k (j : UInt32) (par : Bool), n.toNat - j.toNat = k →
      optBoolOfU8 (scanB32 P ds D n d i j (if par then 1 else 0)) =
        ExecF.scanB P.fpre dsF DF d.toNat i.toNat j.toNat par := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j par hkj
      unfold scanB32 ExecF.scanB
      by_cases hjn : j.toNat < n.toNat
      · have hjDF : j.toNat < DF.size := by omega
        rw [dif_pos hjn, dif_pos hjDF]
        have hj1 : (j + 1).toNat = j.toNat + 1 := by
          have := UInt32.toNat_lt n
          rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
        by_cases hji : j = i
        · subst hji
          simp only [beq_self_eq_true, ↓reduceIte]
          have := ih (n.toNat - (j + 1).toNat) (by omega) (j + 1) par rfl
          simpa only [hj1] using this
        · have hji_u : (j == i) = false := beq_false_of_ne hji
          have hji_n : (j.toNat == i.toNat) = false :=
            beq_false_of_ne (fun h => hji (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)))
          simp only [hji_u, hji_n, Bool.false_eq_true, ↓reduceIte]
          have ⟨hdsj, hdsj_lt⟩ := hds_eq j.toNat hjn
          have hDj : (D.getD j.toNat 0).toNat = DF[j.toNat]'hjDF := by
            rw [hD_eq j.toNat hjn]; simp [Array.getD, hjDF]
          have hidx : (ds.getD j.toNat 0 * P.m + d).toNat = dsF.getD j.toNat 0 * M.m + d.toNat := by
            rw [idx_u32_toNat M P hm_lt hPm _ _ (by omega) hd, hdsj]
          have hcov : (P.covT32.getD (ds.getD j.toNat 0 * P.m + d).toNat 0).toNat =
              P.fpre.covT.getD (dsF.getD j.toNat 0 * P.fpre.m + d.toNat) 0 := by
            rw [hidx, hPf, hP]
            exact mkPreP2_covT32_eq M hok' (dsF.getD j.toNat 0) d.toNat hdsj_lt hd
          set x32 := P.covT32.getD (ds.getD j.toNat 0 * P.m + d).toNat 0 &&& D.getD j.toNat 0
          set xN := P.fpre.covT.getD (dsF.getD j.toNat 0 * P.fpre.m + d.toNat) 0 &&& DF[j.toNat]'hjDF
          have hx_eq : x32.toNat = xN := by
            simp only [x32, xN, UInt32.toNat_and, hcov, hDj]
          by_cases hx0 : x32 = 0
          · have hxN0 : xN = 0 := by rw [← hx_eq, hx0]; rfl
            simp only [hx0, hxN0, beq_self_eq_true, ↓reduceIte]
            have := ih (n.toNat - (j + 1).toNat) (by omega) (j + 1) par rfl
            simpa only [hj1] using this
          · have hx0_u : (x32 == 0) = false := beq_false_of_ne hx0
            have hx0_n : (xN == 0) = false := beq_false_of_ne (fun h => hx0 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change x32.toNat = (0 : UInt32).toNat; rw [hx_eq, h]; rfl))))
            simp only [hx0_u, hx0_n, Bool.false_eq_true, ↓reduceIte]
            by_cases hxd : x32 = D.getD j.toNat 0
            · have hxNd : xN = DF[j.toNat]'hjDF := by rw [← hx_eq, hxd, hDj]
              simp only [hxd, hxNd, beq_self_eq_true, ↓reduceIte]
              have hpar_xor : ((if par then (1 : UInt8) else 0) ^^^ 1) = (if (!par) then 1 else 0) := by
                cases par <;> rfl
              rw [hpar_xor]
              have := ih (n.toNat - (j + 1).toNat) (by omega) (j + 1) (!par) rfl
              simpa only [hj1] using this
            · have hxd_u : (x32 == D.getD j.toNat 0) = false := beq_false_of_ne hxd
              have hxd_n : (xN == DF[j.toNat]'hjDF) = false :=
                beq_false_of_ne (fun h => hxd (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change x32.toNat = (D.getD j.toNat 0).toNat; rw [hx_eq, h, hDj]))))
              simp only [hxd_u, hxd_n, Bool.false_eq_true, ↓reduceIte]
              rfl
      · have hjDF : ¬ j.toNat < DF.size := by omega
        rw [dif_neg hjn, dif_neg hjDF]
        cases par <;> rfl
  intro par
  exact hmeas (n.toNat - j.toNat) j par rfl

lemma anyDomZero_sound (D : Array UInt32) (DF : Array Nat) (n : UInt32)
    (hDF_sz : DF.size = n.toNat)
    (hD_eq : ∀ j, j < n.toNat → (D.getD j 0).toNat = DF.getD j 0) :
    ∀ (j : UInt32), anyDomZero D n j = true → DF.any (· == 0) = true := by
  have hmeas : ∀ k (j : UInt32), n.toNat - j.toNat = k →
      anyDomZero D n j = true → DF.any (· == 0) = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j hkj hany
      unfold anyDomZero at hany
      by_cases hjn : j.toNat < n.toNat
      · rw [dif_pos hjn] at hany
        by_cases h0 : (D.getD j.toNat 0 == 0) = true
        · have hDj0 : DF.getD j.toNat 0 = 0 := by
            rw [← hD_eq j.toNat hjn]
            have : D.getD j.toNat 0 = 0 := beq_iff_eq.mp h0
            rw [this]; rfl
          have hjDF : j.toNat < DF.size := by omega
          rw [Array.any_eq_true]
          refine ⟨j.toNat, hjDF, ?_⟩
          have hget : DF[j.toNat]'hjDF = DF.getD j.toNat 0 := Array.getElem_eq_getD 0
          rw [hget, hDj0]; rfl
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hany
          have hj1 : (j + 1).toNat = j.toNat + 1 := by
            have := UInt32.toNat_lt n
            rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
          exact ih (n.toNat - (j + 1).toNat) (by omega) (j + 1) rfl hany
      · rw [dif_neg hjn] at hany; exact absurd hany (by decide)
  intro j
  exact hmeas (n.toNat - j.toNat) j rfl

/-! ## 3. `nodupAndPairOK` and list-prefix packing / nodup lemmas -/

lemma nodupAndPairOK_spec (M : Mx) (P : PreP2) (avail : ByteArray) (loc ds : Array UInt32)
    (d k : UInt32) (hd : d.toNat < M.m)
    (hP : P = mkPreP2 M) (hok : P.ok32 = true)
    (hpair : ∀ a b, a < M.m → b < M.m →
      ((loc.getD a 0 &&& P.sharedMask.getD (a * P.m.toNat + b) 0) == 0) =
      (P.fpre.shared.getD (a * M.m + b) []).all (fun c => avail.get! c == 0))
    (hds_lt : ∀ j, j < k.toNat → (ds.getD j 0).toNat < M.m) :
    ∀ (j : UInt32), nodupAndPairOK P loc ds d k j = true →
      ∀ idx, j.toNat ≤ idx → idx < k.toNat →
        (ds.getD idx 0).toNat ≠ d.toNat ∧
        (P.fpre.shared.getD ((ds.getD idx 0).toNat * M.m + d.toNat) []).all (fun c => avail.get! c == 0) = true := by
  have hok' : (mkPreP2 M).ok32 = true := hP ▸ hok
  have ⟨_, hm_lt, hPm, _⟩ := mkPreP2_ok32_props M hok'
  rw [← hP] at hPm
  have hmeas : ∀ rem (j : UInt32), k.toNat - j.toNat = rem →
      nodupAndPairOK P loc ds d k j = true →
      ∀ idx, j.toNat ≤ idx → idx < k.toNat →
        (ds.getD idx 0).toNat ≠ d.toNat ∧
        (P.fpre.shared.getD ((ds.getD idx 0).toNat * M.m + d.toNat) []).all (fun c => avail.get! c == 0) = true := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | _ rem ih =>
      intro j hrem hokN idx hj_le hidx_lt
      unfold nodupAndPairOK at hokN
      have hjk : j.toNat < k.toNat := by omega
      rw [dif_pos hjk] at hokN
      set a := ds.getD j.toNat 0
      have ha_lt : a.toNat < M.m := hds_lt j.toNat hjk
      by_cases had : (a == d) = true
      · rw [if_pos had] at hokN; exact absurd hokN (by decide)
      · rw [if_neg had] at hokN
        have hidx_eq : (a * P.m + d).toNat = a.toNat * P.m.toNat + d.toNat := by
          rw [idx_u32_toNat M P hm_lt hPm a d ha_lt hd, hPm]
        by_cases hsh : ((loc.getD a.toNat 0 &&& P.sharedMask.getD (a * P.m + d).toNat 0) != 0) = true
        · rw [if_pos hsh] at hokN; exact absurd hokN (by decide)
        · rw [if_neg hsh] at hokN
          by_cases hjeq : j.toNat = idx
          · subst hjeq
            refine ⟨fun heq => had (beq_iff_eq.mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))), ?_⟩
            rw [← hpair a.toNat d.toNat ha_lt hd, ← hidx_eq]
            simp only [bne_iff_ne, ne_eq, not_not] at hsh
            exact beq_iff_eq.mpr hsh
          · have hj1 : (j + 1).toNat = j.toNat + 1 := by
              have := UInt32.toNat_lt k
              rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
            exact ih (k.toNat - (j + 1).toNat) (by omega) (j + 1) rfl hokN idx (by omega) hidx_lt
  intro j
  exact hmeas (k.toNat - j.toNat) j rfl

/-! ## 4. Appending to `nodupN` and `packP` (for streaming prefix → full list) -/

private lemma notIn_append (a : Nat) (l1 l2 : List Nat) :
    notIn a (l1 ++ l2) = (notIn a l1 && notIn a l2) := by
  induction l1 with
  | nil => simp [notIn]
  | cons x xs ih => simp [notIn, ih, Bool.and_assoc]

private lemma nodupN_append_singleton (l : List Nat) (d : Nat)
    (hl : nodupN l = true) (hnd : ∀ a ∈ l, a ≠ d) :
    nodupN (l ++ [d]) = true := by
  induction l with
  | nil => simp [nodupN, notIn]
  | cons x xs ih =>
    simp only [nodupN, Bool.and_eq_true] at hl
    simp only [List.cons_append, nodupN, notIn_append, Bool.and_eq_true]
    refine ⟨⟨hl.1, ?_⟩, ih hl.2 (fun a ha => hnd a (List.mem_cons_of_mem _ ha))⟩
    have hxd : x ≠ d := hnd x (List.mem_cons_self ..)
    simp [notIn, bne_iff_ne, hxd]

private lemma pairOK_append_singleton (P : Pre) (avail : ByteArray) (a : Nat) (l : List Nat) (d : Nat)
    (hl : pairOK P avail a l = true)
    (had : (P.shared.getD (a * P.m + d) []).all (fun c => avail.get! c == 0) = true) :
    pairOK P avail a (l ++ [d]) = true := by
  induction l with
  | nil => simp only [List.nil_append, pairOK, had, Bool.and_self]
  | cons b bs ih =>
    simp only [pairOK, Bool.and_eq_true] at hl
    simp only [List.cons_append, pairOK, Bool.and_eq_true]
    exact ⟨hl.1, ih hl.2⟩

private lemma packP_append_singleton (P : Pre) (avail : ByteArray) (l : List Nat) (d : Nat)
    (hl : packP P avail l = true)
    (hpd : ∀ a ∈ l, (P.shared.getD (a * P.m + d) []).all (fun c => avail.get! c == 0) = true) :
    packP P avail (l ++ [d]) = true := by
  induction l with
  | nil => simp [packP, pairOK]
  | cons a as ih =>
    simp only [packP, Bool.and_eq_true] at hl
    simp only [List.cons_append, packP, Bool.and_eq_true]
    exact ⟨pairOK_append_singleton P avail a as d hl.1 (hpd a (List.mem_cons_self ..)),
           ih hl.2 (fun x hx => hpd x (List.mem_cons_of_mem _ hx))⟩

private lemma rdvsAcc_append (data : ByteArray) (k p : Nat) (acc : List Nat) (ds : List Nat) (q : Nat)
    (h : rdvsAcc data k p [] = some (ds, q)) :
    rdvsAcc data k p acc = some (acc.reverse ++ ds, q) := by
  induction k generalizing p acc ds with
  | zero =>
    simp only [rdvsAcc, List.reverse_nil, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩
    simp
  | succ k ih =>
    simp only [rdvsAcc] at h ⊢
    cases hr : rdvF data p with
    | none => simp [hr] at h
    | some xq =>
      rcases xq with ⟨x, q1⟩
      simp only [hr] at h ⊢
      have h1 := ih q1 [x] ds
      -- use a generalized accumulator lemma
      have hgen : ∀ (m p' : Nat) (a1 a2 : List Nat) (res : List Nat) (q' : Nat),
          rdvsAcc data m p' a1 = some (res, q') →
          rdvsAcc data m p' (a1 ++ a2) = some (a2.reverse ++ res, q') := by
        intro m
        induction m with
        | zero =>
          intro p' a1 a2 res q' h0
          simp only [rdvsAcc, Option.some.injEq, Prod.mk.injEq] at h0 ⊢
          rcases h0 with ⟨rfl, rfl⟩
          simp [List.reverse_append]
        | succ m ihm =>
          intro p' a1 a2 res q' h0
          simp only [rdvsAcc] at h0 ⊢
          cases hr' : rdvF data p' with
          | none => simp [hr'] at h0
          | some yq =>
            rcases yq with ⟨y, q2⟩
            simp only [hr'] at h0 ⊢
            exact ihm q2 (y :: a1) a2 res q' h0
      exact hgen k q1 [x] acc ds q h

private lemma rdPairsAcc_append (data : ByteArray) (k p : Nat) (a1 a2 : List (Nat × Nat))
    (res : List (Nat × Nat)) (q : Nat)
    (h : rdPairsAcc data k p a1 = some (res, q)) :
    rdPairsAcc data k p (a1 ++ a2) = some (a2.reverse ++ res, q) := by
  induction k generalizing p a1 res with
  | zero =>
    simp only [rdPairsAcc, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩
    simp [List.reverse_append]
  | succ k ih =>
    simp only [rdPairsAcc] at h ⊢
    cases h1 : rdvF data p with
    | none => simp [h1] at h
    | some aq =>
      rcases aq with ⟨a, q1⟩
      simp only [h1] at h ⊢
      cases h2 : rdvF data q1 with
      | none => simp [h2] at h
      | some br =>
        rcases br with ⟨b, r⟩
        simp only [h2] at h ⊢
        exact ih r ((a, b) :: a1) res h

private lemma array_set!_getD {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v d : α)
    (hi : i < a.size) (hj : j < a.size) :
    (a.set! i v).getD j d = if i = j then v else a.getD j d := by
  have hsz : (a.set! i v).size = a.size := by simp
  rw [show (a.set! i v).getD j d = (a.set! i v)[j]'(by omega) from (Array.getElem_eq_getD (h := by omega) d).symm]
  rw [show a.getD j d = a[j]'hj from (Array.getElem_eq_getD (h := hj) d).symm]
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi, ↓reduceDIte, Array.getElem_set]

/-! ## 5. Streaming `'P'` leaf soundness (`checkPLoop_sound`) -/

theorem checkPLoop_sound (M : Mx) (P : PreP2) (hP : P = mkPreP2 M) (hokP : P.ok32 = true)
    (data synd avail : ByteArray) (hsz : data.size < 2147483648)
    (loc : Array UInt32)
    (hpair : ∀ a b, a < M.m → b < M.m →
      ((loc.getD a 0 &&& P.sharedMask.getD (a * P.m.toNat + b) 0) == 0) =
      (P.fpre.shared.getD (a * M.m + b) []).all (fun c => avail.get! c == 0))
    (n : UInt32) (hn_pos : 0 < n.toNat) (p0 : UInt32) (dsBuf0 domBuf : Array UInt32) (odd logm nodes : Nat) (chosen : List Nat)
    (hcap : n.toNat ≤ dsBuf0.size) :
    let st' := checkPLoop P data synd loc n 0 p0 dsBuf0 avail odd logm chosen nodes domBuf
    st'.ok = true →
    ∃ ds : List Nat,
      ExecF.rdvsAcc data n.toNat p0.toNat [] = some (ds, st'.pos.toNat) ∧
      st'.pos.toNat ≤ data.size ∧
      ds.length = n.toNat ∧
      ExecF.nodupN ds = true ∧
      ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
      ExecF.packP P.fpre avail ds = true ∧
      st'.avail = avail ∧ st'.synd = synd ∧ st'.loc = loc ∧ st'.odd = odd ∧
      st'.logm = logm ∧ st'.chosen = chosen ∧ st'.nodes = nodes ∧
      st'.domBuf = domBuf ∧ st'.dsBuf.size = dsBuf0.size := by
  have hok' : (mkPreP2 M).ok32 = true := hP ▸ hokP
  have ⟨_, _, hPm, hPf⟩ := mkPreP2_ok32_props M hok'
  rw [← hP] at hPm hPf
  have hPfm : P.fpre.m = M.m := by rw [hPf]; rfl
  -- Generalized loop invariant on prefix `pref` of length `k.toNat` stored in `dsBuf[0..k-1]`
  have hloop : ∀ (rem : Nat) (k p : UInt32) (dsBuf : Array UInt32) (pref : List Nat),
      n.toNat - k.toNat = rem →
      k.toNat ≤ n.toNat →
      dsBuf.size = dsBuf0.size →
      pref.length = k.toNat →
      (∀ j, j < k.toNat → pref.getD j 0 = (dsBuf.getD j 0).toNat) →
      ExecF.nodupN pref = true →
      pref.all (fun d => decide (d < M.m) && synd.get! d == 1) = true →
      ExecF.packP P.fpre avail pref = true →
      let st' := checkPLoop P data synd loc n k p dsBuf avail odd logm chosen nodes domBuf
      st'.ok = true →
      ∃ ds : List Nat,
        ExecF.rdvsAcc data rem p.toNat [] = some (ds, st'.pos.toNat) ∧
        (rem > 0 → st'.pos.toNat ≤ data.size) ∧
        (rem = 0 → st'.pos = p) ∧
        ds.length = rem ∧
        ExecF.nodupN (pref ++ ds) = true ∧
        (pref ++ ds).all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
        ExecF.packP P.fpre avail (pref ++ ds) = true ∧
        st'.avail = avail ∧ st'.synd = synd ∧ st'.loc = loc ∧ st'.odd = odd ∧
        st'.logm = logm ∧ st'.chosen = chosen ∧ st'.nodes = nodes ∧
        st'.domBuf = domBuf ∧ st'.dsBuf.size = dsBuf0.size := by
    intro rem
    induction rem with
    | zero =>
      intro k p dsBuf pref hrem hkn hds_sz hplen _ hnd hall hpk st' hok
      have hkn_eq : ¬ k.toNat < n.toNat := by omega
      have hst' : st' = ⟨avail, synd, loc, odd, logm, chosen, p, nodes, true, dsBuf, domBuf⟩ := by
        dsimp only [st']; unfold checkPLoop; rw [dif_neg hkn_eq]
      rw [hst']
      refine ⟨[], by simp [rdvsAcc], by omega, fun _ => rfl, rfl, ?_, ?_, ?_,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hds_sz⟩
      · simpa using hnd
      · simpa using hall
      · simpa using hpk
    | succ rem ih =>
      intro k p dsBuf pref hrem hkn hds_sz hplen hpref_eq hnd hall hpk st' hok
      have hkn_lt : k.toNat < n.toNat := by omega
      have hst'_unfold : st' =
          let r := rdv64 data p
          if r == rdvNone then ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩
          else
            let d := rdvVal r
            let p' := rdvPos r
            if d < P.m && synd.get! d.toNat == 1 && nodupAndPairOK P loc dsBuf d k 0 then
              checkPLoop P data synd loc n (k + 1) p' (dsBuf.set! k.toNat d) avail odd logm chosen nodes domBuf
            else ⟨avail, synd, loc, odd, logm, chosen, p, nodes, false, dsBuf, domBuf⟩ := by
        dsimp only [st']; conv_lhs => unfold checkPLoop; rw [dif_pos hkn_lt]
      set r := rdv64 data p
      by_cases hr : r = rdvNone
      · rw [hst'_unfold, if_pos (beq_iff_eq.mpr hr)] at hok; simp at hok
      · have hr_b : (r == rdvNone) = false := beq_false_of_ne hr
        rw [hst'_unfold, if_neg (by simp [hr_b])] at hok ⊢
        set d := rdvVal r
        set p' := rdvPos r
        by_cases hcond : (decide (d < P.m) && synd.get! d.toNat == 1 && nodupAndPairOK P loc dsBuf d k 0) = true
        · rw [if_pos hcond] at hok ⊢
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨hdm_u, hsynd_d⟩, hnp⟩
          have hdm : d.toNat < M.m := by rw [← hPm]; exact hdm_u
          have ⟨hrdv, hp'_le⟩ := rdv64_sound_rdvF data p hsz hr
          have hds_lt : ∀ j, j < k.toNat → (dsBuf.getD j 0).toNat < M.m := by
            intro j hj
            rw [← hpref_eq j hj]
            have hmem : pref.getD j 0 ∈ pref := by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
            have h1 := List.all_eq_true.mp hall _ hmem
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            exact h1.1
          have hnp_spec := nodupAndPairOK_spec M P avail loc dsBuf d k hdm hP hokP hpair hds_lt 0 hnp
          have hmem_idx : ∀ a ∈ pref, ∃ j < k.toNat, a = (dsBuf.getD j 0).toNat := by
            intro a ha
            rcases List.getElem_of_mem ha with ⟨j, hj, rfl⟩
            refine ⟨j, by omega, ?_⟩
            have h1 := hpref_eq j (by omega)
            rw [List.getD_eq_getElem _ _ hj] at h1
            exact h1
          have hnd' : ExecF.nodupN (pref ++ [d.toNat]) = true := by
            apply nodupN_append_singleton pref d.toNat hnd
            intro a ha
            rcases hmem_idx a ha with ⟨j, hj, rfl⟩
            exact (hnp_spec j (Nat.zero_le _) hj).1
          have hall' : (pref ++ [d.toNat]).all (fun x => decide (x < M.m) && synd.get! x == 1) = true := by
            simp [hall, hdm, hsynd_d]
          have hpk' : ExecF.packP P.fpre avail (pref ++ [d.toNat]) = true := by
            apply packP_append_singleton P.fpre avail pref d.toNat hpk
            intro a ha
            rcases hmem_idx a ha with ⟨j, hj, rfl⟩
            rw [hPfm]
            exact (hnp_spec j (Nat.zero_le _) hj).2
          have hk1 : (k + 1).toNat = k.toNat + 1 := by
            have := UInt32.toNat_lt n
            rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
          have hds_sz' : (dsBuf.set! k.toNat d).size = dsBuf0.size := by simp [hds_sz]
          have hpref_eq' : ∀ j, j < (k + 1).toNat → (pref ++ [d.toNat]).getD j 0 = ((dsBuf.set! k.toNat d).getD j 0).toNat := by
            intro j hj
            rw [array_set!_getD dsBuf k.toNat j d 0 (by omega) (by omega)]
            by_cases hkj : k.toNat = j
            · subst hkj
              rw [if_pos rfl, List.getD_eq_getElem _ _ (by simp [hplen])]
              simp [hplen]
            · have hj_lt : j < k.toNat := by omega
              rw [if_neg hkj, ← hpref_eq j hj_lt]
              rw [List.getD_eq_getElem _ _ (by simp [hplen]; omega),
                  List.getD_eq_getElem _ _ (by omega)]
              exact List.getElem_append_left (by omega)
          have hih := ih (k + 1) p' (dsBuf.set! k.toNat d) (pref ++ [d.toNat])
            (by omega) (by omega) hds_sz' (by simp [hplen, hk1]) hpref_eq' hnd' hall' hpk' hok
          rcases hih with ⟨ds_tail, hrd_tail, hpos_gt, hpos_z, hlen_tail, hnd_t, hall_t, hpk_t, hrest⟩
          refine ⟨d.toNat :: ds_tail, ?_, ?_, by omega, by simp [hlen_tail], ?_, ?_, ?_, hrest⟩
          · simp only [rdvsAcc, hrdv]
            have := rdvsAcc_append data rem p'.toNat [d.toNat] ds_tail _ hrd_tail
            simpa using this
          · intro _
            cases rem with
            | zero => rw [hpos_z rfl]; exact hp'_le
            | succ _ => exact hpos_gt (by omega)
          · simpa [List.append_assoc] using hnd_t
          · simpa [List.append_assoc] using hall_t
          · simpa [List.append_assoc] using hpk_t
        · rw [if_neg hcond] at hok; simp at hok
  intro st' hok
  have hih := hloop n.toNat 0 p0 dsBuf0 [] (by simp) (Nat.zero_le _) rfl rfl (by intro j hj; simp at hj)
    (by simp [nodupN]) (by simp) (by simp [packP]) hok
  rcases hih with ⟨ds, hrd, hpos_gt, _, hlen, hnd, hall, hpk, hrest⟩
  exact ⟨ds, hrd, hpos_gt hn_pos, hlen, hnd, hall, hpk, hrest⟩

/-! ## 6. Streaming `'S'` leaf soundness (`checkSSteps_sound` & `checkSReadDs_sound`) -/

private lemma scanB32_range (P : PreP2) (ds D : Array UInt32) (n d i : UInt32) :
    ∀ (j : UInt32) (b : UInt8), (b = 0 ∨ b = 1) →
      scanB32 P ds D n d i j b = 0 ∨ scanB32 P ds D n d i j b = 1 ∨ scanB32 P ds D n d i j b = 2 := by
  have hm : ∀ k (j : UInt32) (b : UInt8), n.toNat - j.toNat = k → (b = 0 ∨ b = 1) →
      scanB32 P ds D n d i j b = 0 ∨ scanB32 P ds D n d i j b = 1 ∨ scanB32 P ds D n d i j b = 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro j b hkj hb
      unfold scanB32
      by_cases hjn : j.toNat < n.toNat
      · rw [dif_pos hjn]
        have hj1 : (j + 1).toNat = j.toNat + 1 := by
          have := UInt32.toNat_lt n; rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
        by_cases hji : (j == i) = true
        · rw [if_pos hji]; exact ih (n.toNat - (j + 1).toNat) (by omega) (j + 1) b rfl hb
        · rw [if_neg hji]
          dsimp only
          split_ifs
          · exact ih (n.toNat - (j + 1).toNat) (by omega) (j + 1) b rfl hb
          · exact ih (n.toNat - (j + 1).toNat) (by omega) (j + 1) (b ^^^ 1) rfl (by rcases hb with rfl | rfl <;> decide)
          · right; right; rfl
      · rw [dif_neg hjn]; rcases hb with rfl | rfl <;> simp
  intro j b hb
  exact hm (n.toNat - j.toNat) j b rfl hb

theorem checkSSteps_sound (M : Mx) (P : PreP2) (hP : P = mkPreP2 M) (hokP : P.ok32 = true)
    (data synd avail : ByteArray) (hsz : data.size < 2147483648)
    (dsBuf : Array UInt32) (dsF : Array Nat) (n : UInt32)
    (_hdsF_sz : dsF.size = n.toNat)
    (hds_eq : ∀ j, j < n.toNat → (dsBuf.getD j 0).toNat = dsF.getD j 0 ∧ dsF.getD j 0 < M.m)
    (loc : Array UInt32) (odd logm nodes : Nat) (chosen : List Nat) :
    ∀ (rem : Nat) (p : UInt32) (domBuf : Array UInt32) (DF : Array Nat),
      n.toNat ≤ domBuf.size →
      DF.size = n.toNat →
      (∀ j, j < n.toNat → (domBuf.getD j 0).toNat = DF.getD j 0) →
      let st' := checkSSteps P data synd dsBuf n rem p domBuf avail loc odd logm chosen nodes
      st'.ok = true →
      ∃ (steps : List (Nat × Nat)) (td p4 : Nat) (D' : Array Nat),
        ExecF.rdPairsAcc data rem p.toNat [] = some (steps, p4) ∧
        ExecF.rdvF data p4 = some (td, st'.pos.toNat) ∧
        st'.pos.toNat ≤ data.size ∧
        td < M.m ∧
        steps.all (fun s => decide (s.1 < M.m)) = true ∧
        ExecF.stepsB P.fpre synd dsF steps DF = some D' ∧
        (D'.any (· == 0) || ExecF.termB P.fpre synd dsF D' td) = true ∧
        st'.avail = avail ∧ st'.synd = synd ∧ st'.loc = loc ∧ st'.odd = odd ∧
        st'.logm = logm ∧ st'.chosen = chosen ∧ st'.nodes = nodes ∧
        st'.dsBuf = dsBuf ∧ st'.domBuf.size = domBuf.size := by
  have hok' : (mkPreP2 M).ok32 = true := hP ▸ hokP
  have ⟨_, hm_lt, hPm, hPf⟩ := mkPreP2_ok32_props M hok'
  rw [← hP] at hPm hPf
  intro rem
  induction rem with
  | zero =>
    intro p domBuf DF hdom_cap hDF_sz hD_eq st' hok
    simp only [st', checkSSteps] at hok ⊢
    set rtd := rdv64 data p
    by_cases hr : rtd = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hok; simp at hok
    · have hr_b : (rtd == rdvNone) = false := beq_false_of_ne hr
      rw [if_neg (by simp [hr_b])] at hok ⊢
      set td := rdvVal rtd
      set p5 := rdvPos rtd
      by_cases htd_u : td < P.m
      · rw [if_pos htd_u] at hok ⊢
        have htd : td.toNat < M.m := by rw [← hPm]; exact htd_u
        have ⟨hrdv, hp5_le⟩ := rdv64_sound_rdvF data p hsz hr
        by_cases hzero : anyDomZero domBuf n 0 = true
        · rw [if_pos hzero] at hok ⊢
          have hany := anyDomZero_sound domBuf DF n hDF_sz hD_eq 0 hzero
          exact ⟨[], td.toNat, p.toNat, DF, by simp [rdPairsAcc], hrdv, hp5_le, htd, by simp,
                 by simp [stepsB], by simp [hany], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [if_neg hzero] at hok ⊢
          set par := scanB32 P dsBuf domBuf n td n 0 0
          have hok' : (par != 2 && (par != if synd.get! td.toNat == 1 then 1 else 0)) = true := hok
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok'
          have hscan := scanB32_eq M P hP hokP dsBuf domBuf dsF DF n td n htd hDF_sz hds_eq hD_eq 0 false
          simp only [Bool.false_eq_true, ↓reduceIte, UInt32.toNat_zero] at hscan
          have hterm : ExecF.termB P.fpre synd dsF DF td.toNat = true := by
            unfold ExecF.termB
            rw [hDF_sz, ← hscan]
            rcases scanB32_range P dsBuf domBuf n td n 0 0 (Or.inl rfl) with h0 | h1 | h2
            · change (match optBoolOfU8 par with | none => false | some p => p != (synd.get! td.toNat == 1)) = true
              have h0' : par = 0 := h0
              rw [h0'] at hok' ⊢
              simp only [optBoolOfU8]
              cases hs : (synd.get! td.toNat == 1) <;> simp_all
            · change (match optBoolOfU8 par with | none => false | some p => p != (synd.get! td.toNat == 1)) = true
              have h1' : par = 1 := h1
              rw [h1'] at hok' ⊢
              simp only [optBoolOfU8]
              cases hs : (synd.get! td.toNat == 1) <;> simp_all
            · exact absurd h2 hok'.1
          exact ⟨[], td.toNat, p.toNat, DF, by simp [rdPairsAcc], hrdv, hp5_le, htd, by simp,
                 by simp [stepsB], by simp [hterm], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [if_neg htd_u] at hok; simp at hok
  | succ rem ih =>
    intro p domBuf DF hdom_cap hDF_sz hD_eq st' hok
    simp only [st', checkSSteps] at hok ⊢
    set r1 := rdv64 data p
    by_cases hr1 : r1 = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr1)] at hok; simp at hok
    · have hr1_b : (r1 == rdvNone) = false := beq_false_of_ne hr1
      rw [if_neg (by simp [hr1_b])] at hok ⊢
      set d := rdvVal r1
      set p1 := rdvPos r1
      set r2 := rdv64 data p1
      by_cases hr2 : r2 = rdvNone
      · rw [if_pos (beq_iff_eq.mpr hr2)] at hok; simp at hok
      · have hr2_b : (r2 == rdvNone) = false := beq_false_of_ne hr2
        rw [if_neg (by simp [hr2_b])] at hok ⊢
        set i := rdvVal r2
        set p2 := rdvPos r2
        by_cases hdi : (decide (d < P.m) && decide (i < n)) = true
        · rw [if_pos hdi] at hok ⊢
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdi
          have hd : d.toNat < M.m := by rw [← hPm]; exact hdi.1
          have hi : i.toNat < n.toNat := hdi.2
          set par := scanB32 P dsBuf domBuf n d i 0 0
          by_cases hpar2 : (par == 2) = true
          · rw [if_pos hpar2] at hok; simp at hok
          · rw [if_neg hpar2] at hok ⊢
            have hpar_ne2 : par ≠ 2 := fun h => hpar2 (beq_iff_eq.mpr h)
            have hscan := scanB32_eq M P hP hokP dsBuf domBuf dsF DF n d i hd hDF_sz hds_eq hD_eq 0 false
            simp only [Bool.false_eq_true, ↓reduceIte, UInt32.toNat_zero] at hscan
            have hpar_cases : par = 0 ∨ par = 1 := by
              rcases scanB32_range P dsBuf domBuf n d i 0 0 (Or.inl rfl) with h0 | h1 | h2
              · exact Or.inl h0
              · exact Or.inr h1
              · exact absurd h2 hpar_ne2
            set tgt : UInt8 := if synd.get! d.toNat == 1 then 1 else 0
            set Di := domBuf.getD i.toNat 0
            set ei := dsBuf.getD i.toNat 0
            set cv := P.covT32.getD (ei * P.m + d).toNat 0 &&& Di
            set newD := if tgt != par then cv else Di ^^^ cv
            set parB : Bool := (par == 1)
            have hscan_some : ExecF.scanB P.fpre dsF DF d.toNat i.toNat 0 false = some parB := by
              rw [← hscan]
              change optBoolOfU8 par = some parB
              rcases hpar_cases with h0 | h1
              · simp [h0, parB, optBoolOfU8]
              · simp [h1, parB, optBoolOfU8]
            have ⟨hei_eq, hei_lt⟩ := hds_eq i.toNat hi
            have hei_lt' : ei.toNat < M.m := by rw [show ei.toNat = dsF.getD i.toNat 0 from hei_eq]; exact hei_lt
            have hDi_eq : Di.toNat = DF.getD i.toNat 0 := hD_eq i.toNat hi
            have hidx : (ei * P.m + d).toNat = dsF.getD i.toNat 0 * M.m + d.toNat := by
              rw [idx_u32_toNat M P hm_lt hPm ei d hei_lt' hd, hei_eq]
            have hcov : (P.covT32.getD (ei * P.m + d).toNat 0).toNat =
                P.fpre.covT.getD (dsF.getD i.toNat 0 * P.fpre.m + d.toNat) 0 := by
              rw [hidx, hPf, hP]
              exact mkPreP2_covT32_eq M hok' (dsF.getD i.toNat 0) d.toNat hei_lt hd
            have hcv_eq : cv.toNat = P.fpre.covT.getD (dsF.getD i.toNat 0 * P.fpre.m + d.toNat) 0 &&& DF.getD i.toNat 0 := by
              simp only [cv, UInt32.toNat_and, hcov, hDi_eq]
            have hnewD_eq : newD.toNat =
                (if (synd.get! d.toNat == 1) != parB then
                  P.fpre.covT.getD (dsF.getD i.toNat 0 * P.fpre.m + d.toNat) 0 &&& DF.getD i.toNat 0
                else
                  DF.getD i.toNat 0 ^^^ (P.fpre.covT.getD (dsF.getD i.toNat 0 * P.fpre.m + d.toNat) 0 &&& DF.getD i.toNat 0)) := by
              have hcond_eq : (tgt != par) = ((synd.get! d.toNat == 1) != parB) := by
                rcases hpar_cases with h0 | h1
                · cases hs : (synd.get! d.toNat == 1) <;> simp [tgt, parB, h0, hs]
                · cases hs : (synd.get! d.toNat == 1) <;> simp [tgt, parB, h1, hs]
              simp only [newD, hcond_eq]
              split_ifs
              · exact hcv_eq
              · rw [UInt32.toNat_xor, hDi_eq, hcv_eq]
            set DF1 := DF.set! i.toNat newD.toNat
            have hstepB : ExecF.stepB P.fpre synd dsF DF (d.toNat, i.toNat) = some DF1 := by
              unfold ExecF.stepB
              simp only [hDF_sz, hi, ↓reduceIte, hscan_some, DF1, hnewD_eq]
            have hDF1_sz : DF1.size = n.toNat := by simp [DF1, hDF_sz]
            have hdom_sz' : (domBuf.set! i.toNat newD).size = domBuf.size := by simp
            have hD1_eq : ∀ j, j < n.toNat → ((domBuf.set! i.toNat newD).getD j 0).toNat = DF1.getD j 0 := by
              intro j hj
              rw [array_set!_getD domBuf i.toNat j newD 0 (by omega) (by omega)]
              rw [array_set!_getD DF i.toNat j newD.toNat 0 (by omega) (by omega)]
              split_ifs
              · rfl
              · exact hD_eq j hj
            have ⟨hrdv1, _⟩ := rdv64_sound_rdvF data p hsz hr1
            have ⟨hrdv2, _⟩ := rdv64_sound_rdvF data p1 hsz hr2
            have hih := ih p2 (domBuf.set! i.toNat newD) DF1 (by omega) hDF1_sz hD1_eq hok
            rcases hih with ⟨steps_t, td, p4, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t,
                             h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
            refine ⟨(d.toNat, i.toNat) :: steps_t, td, p4, D', ?_, hrdtd, hp_le, htd_lt, ?_, ?_, hterm_t,
                    h1, h2, h3, h4, h5, h6, h7, h8, by simpa [hdom_sz'] using h9⟩
            · unfold rdPairsAcc
              rw [hrdv1]
              dsimp only
              change (match rdvF data p1.toNat with
                      | none => none
                      | some (b, r) => rdPairsAcc data rem r [(d.toNat, b)]) = some ((d.toNat, i.toNat) :: steps_t, p4)
              rw [hrdv2]
              dsimp only
              have := rdPairsAcc_append data rem p2.toNat [] [(d.toNat, i.toNat)] steps_t p4 hrdp_t
              simpa using this
            · simp [hd, hall_t]
            · simp only [ExecF.stepsB, hstepB, hsteps_t]
        · rw [if_neg hdi] at hok; simp at hok

theorem checkSReadDs_sound (M : Mx) (P : PreP2) (hP : P = mkPreP2 M) (hokP : P.ok32 = true)
    (data synd avail : ByteArray) (hsz : data.size < 2147483648)
    (loc : Array UInt32)
    (hloc : ∀ d, d < M.m → (loc.getD d 0).toNat = availMask avail (M.touch.getD d []) 1 0)
    (hpair : ∀ a b, a < M.m → b < M.m →
      ((loc.getD a 0 &&& P.sharedMask.getD (a * P.m.toNat + b) 0) == 0) =
      (P.fpre.shared.getD (a * M.m + b) []).all (fun c => avail.get! c == 0))
    (n : UInt32) (p0 : UInt32) (dsBuf0 domBuf0 : Array UInt32) (odd logm nodes : Nat) (chosen : List Nat)
    (hcap_ds : n.toNat ≤ dsBuf0.size) (hcap_dom : n.toNat ≤ domBuf0.size) :
    let st' := checkSReadDs P data synd loc n 0 p0 dsBuf0 domBuf0 avail odd logm chosen nodes
    st'.ok = true →
    ∃ (ds : List Nat) (ns : Nat) (steps : List (Nat × Nat)) (td p2 p3 p4 : Nat),
      ExecF.rdvsAcc data n.toNat p0.toNat [] = some (ds, p2) ∧
      ExecF.rdvF data p2 = some (ns, p3) ∧
      ExecF.rdPairsAcc data ns p3 [] = some (steps, p4) ∧
      ExecF.rdvF data p4 = some (td, st'.pos.toNat) ∧
      st'.pos.toNat ≤ data.size ∧
      ds.length = n.toNat ∧
      ExecF.nodupN ds = true ∧
      ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
      ExecF.packP P.fpre avail ds = true ∧
      (∀ (st_ref : St1), st_ref.avail = avail → st_ref.synd = synd →
        ExecF.wipeB P.fpre M st_ref ds steps td = true) ∧
      st'.avail = avail ∧ st'.synd = synd ∧ st'.loc = loc ∧ st'.odd = odd ∧
      st'.logm = logm ∧ st'.chosen = chosen ∧ st'.nodes = nodes ∧
      st'.dsBuf.size = dsBuf0.size ∧ st'.domBuf.size = domBuf0.size := by
  have hok' : (mkPreP2 M).ok32 = true := hP ▸ hokP
  have ⟨_, _, hPm, hPf⟩ := mkPreP2_ok32_props M hok'
  rw [← hP] at hPm hPf
  have hPfm : P.fpre.m = M.m := by rw [hPf]; rfl
  have hloop : ∀ (rem : Nat) (k p : UInt32) (dsBuf domBuf : Array UInt32) (pref : List Nat),
      n.toNat - k.toNat = rem →
      k.toNat ≤ n.toNat →
      dsBuf.size = dsBuf0.size →
      domBuf.size = domBuf0.size →
      pref.length = k.toNat →
      (∀ j, j < k.toNat → pref.getD j 0 = (dsBuf.getD j 0).toNat) →
      (∀ j, j < k.toNat → (domBuf.getD j 0).toNat = availMask avail (M.touch.getD (pref.getD j 0) []) 1 0) →
      ExecF.nodupN pref = true →
      pref.all (fun d => decide (d < M.m) && synd.get! d == 1) = true →
      ExecF.packP P.fpre avail pref = true →
      let st' := checkSReadDs P data synd loc n k p dsBuf domBuf avail odd logm chosen nodes
      st'.ok = true →
      ∃ (ds : List Nat) (ns : Nat) (steps : List (Nat × Nat)) (td p2 p3 p4 : Nat),
        ExecF.rdvsAcc data rem p.toNat [] = some (ds, p2) ∧
        ExecF.rdvF data p2 = some (ns, p3) ∧
        ExecF.rdPairsAcc data ns p3 [] = some (steps, p4) ∧
        ExecF.rdvF data p4 = some (td, st'.pos.toNat) ∧
        st'.pos.toNat ≤ data.size ∧
        ds.length = rem ∧
        ExecF.nodupN (pref ++ ds) = true ∧
        (pref ++ ds).all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
        ExecF.packP P.fpre avail (pref ++ ds) = true ∧
        (∀ (st_ref : St1), st_ref.avail = avail → st_ref.synd = synd →
          ExecF.wipeB P.fpre M st_ref (pref ++ ds) steps td = true) ∧
        st'.avail = avail ∧ st'.synd = synd ∧ st'.loc = loc ∧ st'.odd = odd ∧
        st'.logm = logm ∧ st'.chosen = chosen ∧ st'.nodes = nodes ∧
        st'.dsBuf.size = dsBuf0.size ∧ st'.domBuf.size = domBuf0.size := by
    intro rem
    induction rem with
    | zero =>
      intro k p dsBuf domBuf pref hrem hkn hds_sz hdom_sz hplen hpref_eq hdom_eq hnd hall hpk st' hok
      have hkn_eq : ¬ k.toNat < n.toNat := by omega
      have hkn_val : k.toNat = n.toNat := by omega
      dsimp only [st'] at hok ⊢
      unfold checkSReadDs at hok ⊢
      rw [dif_neg hkn_eq] at hok ⊢
      set rns := rdv64 data p
      by_cases hrns : rns = rdvNone
      · rw [if_pos (beq_iff_eq.mpr hrns)] at hok; simp at hok
      · have hrns_b : (rns == rdvNone) = false := beq_false_of_ne hrns
        rw [if_neg (by simp [hrns_b])] at hok ⊢
        set ns := (rdvVal rns).toNat
        set p3 := rdvPos rns
        have ⟨hrdv_ns, _⟩ := rdv64_sound_rdvF data p hsz hrns
        set dsF := pref.toArray
        set D0 := dsF.map (fun e => availMask avail (M.touch.getD e []) 1 0)
        have hdsF_sz : dsF.size = n.toNat := by simp [dsF, hplen, hkn_val]
        have hD0_sz : D0.size = n.toNat := by simp [D0, hdsF_sz]
        have hds_eq : ∀ j, j < n.toNat → (dsBuf.getD j 0).toNat = dsF.getD j 0 ∧ dsF.getD j 0 < M.m := by
          intro j hj
          have hj_k : j < k.toNat := by omega
          have h1 : dsF.getD j 0 = pref.getD j 0 := by
            rw [show dsF.getD j 0 = dsF[j]'(by omega) from (Array.getElem_eq_getD (h := by omega) 0).symm]
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact List.getElem_toArray (by simpa [dsF] using (show j < dsF.size by omega))
          rw [h1, ← hpref_eq j hj_k]
          refine ⟨rfl, ?_⟩
          have hmem : pref.getD j 0 ∈ pref := by
            rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          have hall1 := List.all_eq_true.mp hall _ hmem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hall1
          exact hall1.1
        have hD_eq : ∀ j, j < n.toNat → (domBuf.getD j 0).toNat = D0.getD j 0 := by
          intro j hj
          have hj_k : j < k.toNat := by omega
          rw [hdom_eq j hj_k]
          have hj_ds : j < dsF.size := by omega
          have hgetD0 : D0.getD j 0 = D0[j]'(by simp [D0, hj_ds]) := (Array.getElem_eq_getD (h := by simp [D0, hj_ds]) 0).symm
          rw [hgetD0]
          have hmap : D0[j]'(by simp [D0, hj_ds]) = availMask avail (M.touch.getD (dsF[j]'hj_ds) []) 1 0 := Array.getElem_map ..
          rw [hmap]
          have hdsj : dsF[j]'hj_ds = pref.getD j 0 := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact List.getElem_toArray (by omega)
          rw [hdsj]
        have hsteps := checkSSteps_sound M P hP hokP data synd avail hsz dsBuf dsF n hdsF_sz hds_eq
          loc odd logm nodes chosen ns p3 domBuf D0 (by omega) hD0_sz hD_eq hok
        rcases hsteps with ⟨steps, td, p4, D', hrdp, hrdtd, hp_le, htd_lt, hsteps_all, hstepsB, hterm,
                            ha, hs, hl, ho, hlg, hc, hno, hds_eq', hdom_sz'⟩
        refine ⟨[], ns, steps, td, p.toNat, p3.toNat, p4, by simp [rdvsAcc], hrdv_ns, hrdp, hrdtd, hp_le, rfl,
                by simpa using hnd, by simpa using hall, by simpa using hpk, ?_,
                ha, hs, hl, ho, hlg, hc, hno, by rw [hds_eq', hds_sz], by rw [hdom_sz', hdom_sz]⟩
        intro st_ref hst_av hst_sy
        simp only [List.append_nil]
        unfold ExecF.wipeB
        have hPfm : P.fpre.m = M.m := by rw [hPf]; rfl
        simp only [hPfm, htd_lt, decide_true, Bool.true_and, hsteps_all, hst_av, hst_sy]
        change (match ExecF.stepsB P.fpre synd dsF steps D0 with
                | none => false
                | some D => D.any (· == 0) || ExecF.termB P.fpre synd dsF D td) = true
        rw [hstepsB]
        exact hterm
    | succ rem ih =>
      intro k p dsBuf domBuf pref hrem hkn hds_sz hdom_sz hplen hpref_eq hdom_eq hnd hall hpk st' hok
      have hkn_lt : k.toNat < n.toNat := by omega
      dsimp only [st'] at hok ⊢
      unfold checkSReadDs at hok ⊢
      rw [dif_pos hkn_lt] at hok ⊢
      set r := rdv64 data p
      by_cases hr : r = rdvNone
      · rw [if_pos (beq_iff_eq.mpr hr)] at hok; simp at hok
      · have hr_b : (r == rdvNone) = false := beq_false_of_ne hr
        rw [if_neg (by simp [hr_b])] at hok ⊢
        set d := rdvVal r
        set p' := rdvPos r
        by_cases hcond : (decide (d < P.m) && synd.get! d.toNat == 1 && nodupAndPairOK P loc dsBuf d k 0) = true
        · rw [if_pos hcond] at hok ⊢
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨hdm_u, hsynd_d⟩, hnp⟩
          have hdm : d.toNat < M.m := by rw [← hPm]; exact hdm_u
          have ⟨hrdv, _⟩ := rdv64_sound_rdvF data p hsz hr
          have hds_lt : ∀ j, j < k.toNat → (dsBuf.getD j 0).toNat < M.m := by
            intro j hj
            rw [← hpref_eq j hj]
            have hmem : pref.getD j 0 ∈ pref := by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
            have h1 := List.all_eq_true.mp hall _ hmem
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            exact h1.1
          have hnp_spec := nodupAndPairOK_spec M P avail loc dsBuf d k hdm hP hokP hpair hds_lt 0 hnp
          have hmem_idx : ∀ a ∈ pref, ∃ j < k.toNat, a = (dsBuf.getD j 0).toNat := by
            intro a ha
            rcases List.getElem_of_mem ha with ⟨j, hj, rfl⟩
            refine ⟨j, by omega, ?_⟩
            have h1 := hpref_eq j (by omega)
            rw [List.getD_eq_getElem _ _ hj] at h1
            exact h1
          have hnd' : ExecF.nodupN (pref ++ [d.toNat]) = true := by
            apply nodupN_append_singleton pref d.toNat hnd
            intro a ha
            rcases hmem_idx a ha with ⟨j, hj, rfl⟩
            exact (hnp_spec j (Nat.zero_le _) hj).1
          have hall' : (pref ++ [d.toNat]).all (fun x => decide (x < M.m) && synd.get! x == 1) = true := by
            simp [hall, hdm, hsynd_d]
          have hpk' : ExecF.packP P.fpre avail (pref ++ [d.toNat]) = true := by
            apply packP_append_singleton P.fpre avail pref d.toNat hpk
            intro a ha
            rcases hmem_idx a ha with ⟨j, hj, rfl⟩
            rw [hPfm]
            exact (hnp_spec j (Nat.zero_le _) hj).2
          have hk1 : (k + 1).toNat = k.toNat + 1 := by
            have := UInt32.toNat_lt n
            rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
          have hds_sz' : (dsBuf.set! k.toNat d).size = dsBuf0.size := by simp [hds_sz]
          have hdom_sz' : (domBuf.set! k.toNat (loc.getD d.toNat 0)).size = domBuf0.size := by simp [hdom_sz]
          have hpref_eq' : ∀ j, j < (k + 1).toNat →
              (pref ++ [d.toNat]).getD j 0 = ((dsBuf.set! k.toNat d).getD j 0).toNat := by
            intro j hj
            rw [array_set!_getD dsBuf k.toNat j d 0 (by omega) (by omega)]
            by_cases hkj : k.toNat = j
            · subst hkj; rw [if_pos rfl, List.getD_eq_getElem _ _ (by simp [hplen])]; simp [hplen]
            · rw [if_neg hkj, ← hpref_eq j (by omega)]
              rw [List.getD_eq_getElem _ _ (by simp [hplen]; omega),
                  List.getD_eq_getElem _ _ (by omega)]
              exact List.getElem_append_left (by omega)
          have hdom_eq' : ∀ j, j < (k + 1).toNat →
              ((domBuf.set! k.toNat (loc.getD d.toNat 0)).getD j 0).toNat =
              availMask avail (M.touch.getD ((pref ++ [d.toNat]).getD j 0) []) 1 0 := by
            intro j hj
            rw [array_set!_getD domBuf k.toNat j (loc.getD d.toNat 0) 0 (by omega) (by omega)]
            by_cases hkj : k.toNat = j
            · subst hkj
              rw [if_pos rfl, List.getD_eq_getElem _ _ (by simp [hplen])]
              rw [List.getElem_append_right (by omega)]
              simp only [hplen, Nat.sub_self, List.getElem_cons_zero]
              exact hloc d.toNat hdm
            · rw [if_neg hkj, hdom_eq j (by omega)]
              congr 2
              have hj_app : j < (pref ++ [d.toNat]).length := by simp [hplen]; omega
              have hj_pr : j < pref.length := by omega
              rw [List.getD_eq_getElem _ _ hj_app, List.getD_eq_getElem _ _ hj_pr]
              exact (List.getElem_append_left hj_pr).symm
          have hih := ih (k + 1) p' (dsBuf.set! k.toNat d) (domBuf.set! k.toNat (loc.getD d.toNat 0))
            (pref ++ [d.toNat]) (by omega) (by omega) hds_sz' hdom_sz' (by simp [hplen, hk1])
            hpref_eq' hdom_eq' hnd' hall' hpk' hok
          rcases hih with ⟨ds_t, ns, steps, td, p2, p3, p4, hrd_t, hrd_ns, hrdp, hrdtd, hp_le, hlen_t,
                           hnd_t, hall_t, hpk_t, hwipe_t, hrest⟩
          refine ⟨d.toNat :: ds_t, ns, steps, td, p2, p3, p4, ?_, hrd_ns, hrdp, hrdtd, hp_le,
                  by simp [hlen_t], by simpa [List.append_assoc] using hnd_t,
                  by simpa [List.append_assoc] using hall_t, by simpa [List.append_assoc] using hpk_t,
                  ?_, hrest⟩
          · simp only [rdvsAcc, hrdv]
            have := rdvsAcc_append data rem p'.toNat [d.toNat] ds_t p2 hrd_t
            simpa using this
          · intro st_ref h1 h2
            simpa [List.append_assoc] using hwipe_t st_ref h1 h2
        · rw [if_neg hcond] at hok; simp at hok
  intro st' hok
  have hih := hloop n.toNat 0 p0 dsBuf0 domBuf0 [] (by simp) (Nat.zero_le _) rfl rfl rfl
    (by intro j hj; simp at hj) (by intro j hj; simp at hj) (by simp [nodupN]) (by simp) (by simp [packP]) hok
  simpa using hih

#print axioms checkPLoop_sound
#print axioms checkSReadDs_sound
end CDCert.TwoLevel.ExecP2
