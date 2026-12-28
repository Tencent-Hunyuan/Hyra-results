import V3Fast32Slack
import V3Fast32KernelProof
import V3Fast32StateProof
import TwoLevel.FastP6Leaf

namespace CDCert.V3.Fast32
open CDCert.Fast CDCert.TwoLevel

 theorem scan_eq_p6 {m n : Nat} (P : Pre m n) (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (d : Fin m) (cnt : Nat) (hcnt : cnt ≤ m) (skip j : Nat) (par : UInt8) :
    scan P ds D d cnt hcnt skip j par =
      ExecP6.scanB32 (Vec.ofFn (fun e : Fin m => mask P e d)) ds D cnt hcnt skip j par := by
  rw [scan, ExecP6.scanB32]
  simp only [ExecP6.vec_get_ofFn]
  split
  · split
    · exact scan_eq_p6 P ds D d cnt hcnt skip (j + 1) par
    · split
      · exact scan_eq_p6 P ds D d cnt hcnt skip (j + 1) par
      · split
        · exact scan_eq_p6 P ds D d cnt hcnt skip (j + 1) (par ^^^ 1)
        · rfl
  · rfl
termination_by cnt - j

 theorem scan_range {m n : Nat} (P : Pre m n) (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (d : Fin m) (cnt : Nat) (hcnt : cnt ≤ m) (skip j : Nat) (par : UInt8)
    (hp : par = 0 ∨ par = 1) :
    scan P ds D d cnt hcnt skip j par = 0 ∨
    scan P ds D d cnt hcnt skip j par = 1 ∨
    scan P ds D d cnt hcnt skip j par = 2 := by
  rw [scan]
  split
  · split
    · exact scan_range P ds D d cnt hcnt skip (j + 1) par hp
    · dsimp only
      split
      · exact scan_range P ds D d cnt hcnt skip (j + 1) par hp
      · split
        · apply scan_range P ds D d cnt hcnt skip (j + 1) (par ^^^ 1)
          rcases hp with rfl | rfl <;> decide
        · exact Or.inr (Or.inr rfl)
  · exact hp.imp_right Or.inl
termination_by cnt - j

 theorem readSteps_cons (data : ByteArray) (width p k : Nat) :
    Native.readSteps data width p (k + 1) =
      (Native.readId data width p, (data.get! (p + width)).toNat) ::
        Native.readSteps data width (p + width + 1) k := by
  simp only [Native.readSteps, List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_apply, Nat.zero_mul, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  have h : p + (i + 1) * (width + 1) = p + width + 1 + i * (width + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  change (Native.readId data width (p + (i + 1) * (width + 1)), (data.get! (p + (i + 1) * (width + 1) + width)).toNat) = _
  rw [h]


section
variable {m n : Nat} (N : Native.Pre) (P : Pre m n) (s : State m) (r : Native.State)
variable (hm : N.m = m)
variable (hmask : ∀ e d : Fin m, (mask P e d).toNat = Native.maskAt N e.val d.val)
variable (hloc : ∀ d : Fin m, (s.loc.get d.val d.isLt).toNat = r.loc.getD d.val 0)
variable (hsynd : ∀ d : Nat, d < m → oddAt s d = (r.synd.get! d == 1))

include hm hmask in
 theorem scan_sound (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (dsF DF : Array Nat) (d : Fin m) (cnt : Nat) (hcnt : cnt ≤ m)
    (hsize : DF.size = cnt)
    (hds : ∀ j (hj : j < cnt), (ds.get j (Nat.lt_of_lt_of_le hj hcnt)).val = dsF.getD j 0)
    (hD : ∀ j (hj : j < cnt), (D.get j (Nat.lt_of_lt_of_le hj hcnt)).toNat = DF.getD j 0)
    (skip j : Nat) (par : Bool) :
    ExecP6.optBoolOfU8 (scan P ds D d cnt hcnt skip j (if par then 1 else 0)) =
      ExecF.scanB (Native.legacyView N) dsF DF d.val skip j par := by
  rw [scan_eq_p6]
  apply ExecP6.scanB32_p6_eq (Native.legacyView N) hm _ ds D dsF DF d.val cnt skip hcnt hsize
    _ hds hD j par
  intro e he
  rw [ExecP6.vec_get_ofFn, hmask]
  simp only [Native.maskAt, Native.legacyView, hm]

include hm hmask hsynd in
 theorem terminal_sound (cnt : Nat) (hcnt : cnt ≤ m)
    (ds : Vec (Fin m) m) (D : Vec UInt32 m) (dsF DF : Array Nat) (td : Fin m)
    (hsize : DF.size = cnt)
    (hds : ∀ j (hj : j < cnt), (ds.get j (Nat.lt_of_lt_of_le hj hcnt)).val = dsF.getD j 0)
    (hD : ∀ j (hj : j < cnt), (D.get j (Nat.lt_of_lt_of_le hj hcnt)).toNat = DF.getD j 0)
    (h : terminal P s cnt hcnt ds D td = true) :
    (DF.any (· == 0) || ExecF.termB (Native.legacyView N) r.synd dsF DF td.val) = true := by
  simp only [terminal, Bool.or_eq_true] at h ⊢
  rcases h with hz | ht
  · exact Or.inl (ExecP6.anyDomZero_p6_sound D DF cnt hcnt hsize hD 0 hz)
  · right
    have hscan := scan_sound N P hm hmask ds D dsF DF td cnt hcnt hsize hds hD cnt 0 false
    simp only [Bool.false_eq_true, if_false] at hscan
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
    unfold ExecF.termB
    rw [hsize, ← hscan]
    have hsy := hsynd td.val td.isLt
    rcases scan_range P ds D td cnt hcnt cnt 0 0 (Or.inl rfl) with h0 | h1 | h2
    · rw [h0] at ht ⊢
      simp only [ExecP6.optBoolOfU8]
      cases hs : (r.synd.get! td.val == 1) <;> simp_all
    · rw [h1] at ht ⊢
      simp only [ExecP6.optBoolOfU8]
      cases hs : (r.synd.get! td.val == 1) <;> simp_all
    · exact False.elim (ht.1 h2)
include hm hmask hsynd in
 theorem stepsBytes_sound (data : ByteArray) (width cnt : Nat) (hcnt : cnt ≤ m)
    (ds : Vec (Fin m) m) (dsF : Array Nat) (td : Fin m)
    (hds : ∀ j (hj : j < cnt), (ds.get j (Nat.lt_of_lt_of_le hj hcnt)).val = dsF.getD j 0)
    (left p : Nat) (D : Vec UInt32 m) (DF : Array Nat) (hsize : DF.size = cnt)
    (hD : ∀ j (hj : j < cnt), (D.get j (Nat.lt_of_lt_of_le hj hcnt)).toNat = DF.getD j 0)
    (h : stepsBytes P s data width cnt hcnt ds td left p D = true) :
    ∃ D', (Native.readSteps data width p left).all (fun step => decide (step.1 < N.m)) = true ∧
      ExecF.stepsB (Native.legacyView N) r.synd dsF (Native.readSteps data width p left) DF = some D' ∧
      (D'.any (· == 0) || ExecF.termB (Native.legacyView N) r.synd dsF D' td.val) = true := by
  induction left generalizing p D DF with
  | zero =>
    refine ⟨DF, by simp [Native.readSteps], by simp [Native.readSteps, ExecF.stepsB], ?_⟩
    exact terminal_sound N P s r hm hmask hsynd cnt hcnt ds D dsF DF td hsize hds hD h
  | succ left ih =>
    rw [stepsBytes] at h
    split at h
    · rename_i hd
      split at h
      · rename_i hi
        dsimp only at h
        split at h
        · contradiction
        · rename_i hp2
          let d := Native.readId data width p
          let i := (data.get! (p + width)).toNat
          let par := scan P ds D ⟨d, hd⟩ cnt hcnt i 0 0
          have hpar_ne2 : par ≠ 2 := fun he => hp2 (beq_iff_eq.mpr he)
          have hpar_cases : par = 0 ∨ par = 1 := by
            rcases scan_range P ds D ⟨d, hd⟩ cnt hcnt i 0 0 (Or.inl rfl) with h0 | h1 | h2
            · exact Or.inl h0
            · exact Or.inr h1
            · exact False.elim (hpar_ne2 h2)
          let parB := par == 1
          have hscan := scan_sound N P hm hmask ds D dsF DF ⟨d, hd⟩ cnt hcnt hsize hds hD i 0 false
          simp only [Bool.false_eq_true, if_false] at hscan
          have hscan_some : ExecF.scanB (Native.legacyView N) dsF DF d i 0 false = some parB := by
            rw [← hscan]
            change ExecP6.optBoolOfU8 par = some parB
            rcases hpar_cases with h0 | h1
            · simp [h0, parB, ExecP6.optBoolOfU8]
            · simp [h1, parB, ExecP6.optBoolOfU8]
          have hi' : i < cnt := hi
          have him : i < m := Nat.lt_of_lt_of_le hi hcnt
          let Di := D.get i him
          let e := ds.get i him
          let cv := mask P e ⟨d, hd⟩ &&& Di
          let tgt : UInt8 := if oddAt s d then 1 else 0
          let newD := if tgt != par then cv else Di ^^^ cv
          have he : e.val = dsF.getD i 0 := hds i hi
          have hDi : Di.toNat = DF.getD i 0 := hD i hi
          have hcv : cv.toNat = (Native.legacyView N).covT.getD (dsF.getD i 0 * N.m + d) 0 &&& DF.getD i 0 := by
            rw [UInt32.toNat_and, hmask, hDi]
            simp only [Native.maskAt, Native.legacyView, he]
          have hcond : (tgt != par) = ((r.synd.get! d == 1) != parB) := by
            rcases hpar_cases with h0 | h1
            · simp only [tgt, parB, h0, hsynd d hd]
              cases (r.synd.get! d == 1) <;> rfl
            · simp only [tgt, parB, h1, hsynd d hd]
              cases (r.synd.get! d == 1) <;> rfl
          have hnewD : newD.toNat =
              (if (r.synd.get! d == 1) != parB then
                (Native.legacyView N).covT.getD (dsF.getD i 0 * N.m + d) 0 &&& DF.getD i 0
              else DF.getD i 0 ^^^ ((Native.legacyView N).covT.getD (dsF.getD i 0 * N.m + d) 0 &&& DF.getD i 0)) := by
            simp only [newD, hcond]
            split_ifs
            · exact hcv
            · rw [UInt32.toNat_xor, hDi, hcv]
          let DF1 := DF.set! i newD.toNat
          have hstep : ExecF.stepB (Native.legacyView N) r.synd dsF DF (d, i) = some DF1 := by
            unfold ExecF.stepB
            rw [if_pos (by omega), hscan_some]
            simp only [DF1, hnewD, Native.legacyView]
          have hsize1 : DF1.size = cnt := by simp [DF1, hsize]
          have hD1 : ∀ j (hj : j < cnt),
              ((D.set i newD him).get j (Nat.lt_of_lt_of_le hj hcnt)).toNat = DF1.getD j 0 := by
            intro j hj
            rw [ExecP6.vec_get_set, array_getD_set DF i j _ (by omega)]
            by_cases heq : i = j
            · simp only [heq, if_true]
            · simp only [heq, if_false, hD j hj]
          obtain ⟨D', hbound, hsteps, hterm⟩ := ih (p + width + 1) (D.set i newD him) DF1 hsize1 hD1 h
          refine ⟨D', ?_, ?_, hterm⟩
          · rw [readSteps_cons, List.all_cons]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hm.symm ▸ hd, hbound⟩
          · rw [readSteps_cons]
            change (match ExecF.stepB (Native.legacyView N) r.synd dsF DF (d, i) with
              | none => none
              | some D1 => ExecF.stepsB (Native.legacyView N) r.synd dsF
                  (Native.readSteps data width (p + width + 1) left) D1) = some D'
            rw [hstep]
            exact hsteps
      · contradiction
    · contradiction

include hm hmask hloc hsynd in
 theorem loadSlack_sound (data : ByteArray) (width idsBase stepsBase stepCount cnt : Nat)
    (hcnt : cnt ≤ m) (td : Fin m) (left : Nat) (hleft : left ≤ cnt)
    (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (hds : ∀ j (hj : j < cnt), left ≤ j →
      (ds.get j (Nat.lt_of_lt_of_le hj hcnt)).val = Native.idAt data width idsBase j)
    (hD : ∀ j (hj : j < cnt), left ≤ j →
      (D.get j (Nat.lt_of_lt_of_le hj hcnt)).toNat = r.loc.getD (Native.idAt data width idsBase j) 0)
    (h : loadSlack P s data width idsBase stepsBase stepCount cnt hcnt td left hleft ds D = true) :
    Native.slackCheck N r (Native.readIds data width idsBase cnt)
      (Native.readSteps data width stepsBase stepCount) td.val = true := by
  induction left generalizing ds D with
  | zero =>
    let dsF := (Native.readIds data width idsBase cnt).toArray
    let DF := dsF.map (fun e => r.loc.getD e 0)
    have hsize : DF.size = cnt := by simp [DF, dsF, Native.readIds]
    have hget : ∀ j (hj : j < cnt), dsF.getD j 0 = Native.idAt data width idsBase j := by
      intro j hj
      simp [dsF, Native.readIds, Array.getD_eq_getD_getElem?, hj]
    have hgetD : ∀ j (hj : j < cnt), DF.getD j 0 = r.loc.getD (Native.idAt data width idsBase j) 0 := by
      intro j hj
      simp [DF, dsF, Native.readIds, Array.getD_eq_getD_getElem?, hj]
    obtain ⟨D', hbound, hsteps, hterm⟩ := stepsBytes_sound N P s r hm hmask hsynd data width cnt hcnt ds dsF td
      (fun j hj => (hds j hj (by omega)).trans (hget j hj).symm)
      stepCount stepsBase D DF hsize
      (fun j hj => (hD j hj (by omega)).trans (hgetD j hj).symm) h
    unfold Native.slackCheck
    dsimp only [DF, dsF] at hsteps hterm
    have htd : td.val < N.m := hm.symm ▸ td.isLt
    simp only [htd, decide_true, hbound, Bool.and_self, hsteps, hterm, Bool.true_and]
  | succ left ih =>
    rw [loadSlack] at h
    split at h
    · rename_i he
      apply ih (Nat.le_trans (Nat.le_succ _) hleft) _ _ _ _ h
      · intro j hj hjleft
        rw [ExecP6.vec_get_set]
        by_cases hjl : left = j
        · simp only [hjl, if_true]
        · simp only [hjl, if_false]
          exact hds j hj (by omega)
      · intro j hj hjleft
        rw [ExecP6.vec_get_set]
        by_cases hjl : left = j
        · simp only [hjl, if_true]
          exact hloc ⟨Native.idAt data width idsBase j, hjl ▸ he⟩
        · simp only [hjl, if_false]
          exact hD j hj (by omega)
    · contradiction

include hm hmask hloc hsynd in
 theorem slackBytes_sound (data : ByteArray) (width idsBase count stepsBase stepCount td : Nat)
    (h : slackBytes P s data width idsBase count stepsBase stepCount td = true) :
    Native.slackCheck N r (Native.readIds data width idsBase count)
      (Native.readSteps data width stepsBase stepCount) td = true := by
  unfold slackBytes at h
  split at h
  · rename_i hcnt
    split at h
    · rename_i htd
      apply loadSlack_sound N P s r hm hmask hloc hsynd data width idsBase stepsBase stepCount count hcnt
        ⟨td, htd⟩ count (Nat.le_refl _) s.dsBuf s.domBuf (fun j hj hle => by omega)
        (fun j hj hle => by omega) h
    · contradiction
  · contradiction

end

#print axioms slackBytes_sound

end CDCert.V3.Fast32
