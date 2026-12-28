import V3NativeSlack
import V3NativeStateProof
import TwoLevel.FastWipe

namespace CDCert.V3.Native
open CDCert CDCert.Fast CDCert.TwoLevel

 theorem pmask_testBit (p : Nat → Bool) (xs : List Nat) (i : Nat) :
    (ExecF.pmask p xs).testBit i =
      (decide (i < xs.length) && p (xs.getD i 0)) := by
  induction xs generalizing i with
  | nil => simp [ExecF.pmask]
  | cons c cs ih =>
    cases i with
    | zero => simpa using ExecF.pmask_cons_bit p c cs
    | succ i =>
      rw [← Nat.testBit_div_two, ExecF.pmask_cons_div, ih]
      simp

 theorem cov_touch (E : Cols) (hwf : E.WF) (c d : Nat)
    (hc : c < E.n) (hd : d < E.m) :
    Exec.cov (ofCols E) (Exec.incOf (ofCols E)) c d =
      decide (c ∈ (ofCols E).touch.getD d []) := by
  rw [TwoLevel.cov_iff E hc hd, Fast.stmt_touch E hwf d hd]
  have hmem : c ∈ (((List.finRange E.n).filter
      (fun x => decide (d ∈ E.supp.getD x.val []))).map Fin.val) ↔
      d ∈ E.supp.getD c [] := by
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro h
      exact ⟨⟨c, hc⟩, h, rfl⟩
  change decide ((if d ∈ E.supp.getD c [] then (1 : ZMod 2) else 0) = 1) = _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [hmem]
  by_cases h : d ∈ E.supp.getD c [] <;> simp [h]

 theorem mask_eq_covT (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) (e d : Nat) (he : e < E.m) (hd : d < E.m) :
    maskAt P e d = (ExecF.mkPre (ofCols E)).covT.getD (e * E.m + d) 0 := by
  change maskAt P e d = (ExecF.mkPre (ofCols E)).covT.getD (e * (ofCols E).m + d) 0
  rw [ExecF.covT_get (ofCols E) e d he hd]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pmask_testBit]
  apply Bool.eq_iff_iff.mpr
  rw [hp.mask_spec e he d hd i, Bool.and_eq_true, decide_eq_true_eq]
  have hrow := hp.touch_get e
  have hlen : (P.touch.getD e #[]).size = ((ofCols E).touch.getD e []).length := by
    rw [← hrow, Array.length_toList]
  have hget : (P.touch.getD e #[]).getD i 0 = ((ofCols E).touch.getD e []).getD i 0 := by
    rw [← hrow]
    simp
  rw [hlen, hget]
  constructor
  · rintro ⟨hi, hm⟩
    refine ⟨hi, ?_⟩
    have hc : ((ofCols E).touch.getD e []).getD i 0 < E.n := by
      apply Fast.touch_lt E hwf e
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    rw [cov_touch E hwf _ d hc hd]
    exact decide_eq_true hm
  · rintro ⟨hi, hm⟩
    refine ⟨hi, ?_⟩
    have hc : ((ofCols E).touch.getD e []).getD i 0 < E.n := by
      apply Fast.touch_lt E hwf e
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    rw [cov_touch E hwf _ d hc hd] at hm
    exact of_decide_eq_true hm

 theorem legacyView_covT (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) :
    (legacyView P).covT = (ExecF.mkPre (ofCols E)).covT := by
  change P.mask = _
  apply Array.ext
  · simpa [ExecF.mkPre] using hp.mask_size
  · intro k hleft hright
    have hk : k < E.m * E.m := by simpa [hp.mask_size] using hleft
    have hm : 0 < E.m := by nlinarith
    have he : k / E.m < E.m := (Nat.div_lt_iff_lt_mul hm).mpr hk
    have hd : k % E.m < E.m := Nat.mod_lt _ hm
    have hidx : k / E.m * E.m + k % E.m = k := by simpa only [Nat.mul_comm] using Nat.div_add_mod k E.m
    have h := mask_eq_covT E hwf P hp (k / E.m) (k % E.m) he hd
    have hpm : P.m = E.m := hp.m_eq
    simp only [maskAt, hpm, hidx] at h
    simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hleft,
      Array.getElem?_eq_getElem hright, Option.getD_some] using h

 theorem scanB_congr (P Q : ExecF.Pre) (hm : P.m = Q.m) (hcov : P.covT = Q.covT)
    (ds D : Array Nat) (d i j : Nat) (par : Bool) :
    ExecF.scanB P ds D d i j par = ExecF.scanB Q ds D d i j par := by
  conv_lhs => rw [ExecF.scanB]
  conv_rhs => rw [ExecF.scanB]
  simp only [hm, hcov]
  split
  · split
    · exact scanB_congr P Q hm hcov ds D d i (j + 1) par
    · split
      · exact scanB_congr P Q hm hcov ds D d i (j + 1) par
      · split
        · exact scanB_congr P Q hm hcov ds D d i (j + 1) (!par)
        · rfl
  · rfl
termination_by D.size - j

 theorem stepB_congr (P Q : ExecF.Pre) (hm : P.m = Q.m) (hcov : P.covT = Q.covT)
    (synd : ByteArray) (ds D : Array Nat) (step : Nat × Nat) :
    ExecF.stepB P synd ds D step = ExecF.stepB Q synd ds D step := by
  simp only [ExecF.stepB, scanB_congr P Q hm hcov, hm, hcov]

 theorem stepsB_congr (P Q : ExecF.Pre) (hm : P.m = Q.m) (hcov : P.covT = Q.covT)
    (synd : ByteArray) (ds : Array Nat) (steps : List (Nat × Nat)) (D : Array Nat) :
    ExecF.stepsB P synd ds steps D = ExecF.stepsB Q synd ds steps D := by
  induction steps generalizing D with
  | nil => rfl
  | cons step steps ih =>
    simp only [ExecF.stepsB, stepB_congr P Q hm hcov]
    split <;> simp_all

 theorem termB_congr (P Q : ExecF.Pre) (hm : P.m = Q.m) (hcov : P.covT = Q.covT)
    (synd : ByteArray) (ds D : Array Nat) (td : Nat) :
    ExecF.termB P synd ds D td = ExecF.termB Q synd ds D td := by
  simp only [ExecF.termB, scanB_congr P Q hm hcov]

 theorem loc_eq_availMask (M : Mx) (P : Pre) (hp : P.WF M) (s : State)
    (hloc : LocInv P s.avail s.loc) (d : Nat) (hd : d < M.m) :
    s.loc.getD d 0 = ExecF.availMask s.avail (M.touch.getD d []) 1 0 := by
  rw [ExecF.availMask_eq, Nat.zero_add, Nat.one_mul]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hloc.2 d (by simpa only [hp.touch_size] using hd), pmask_testBit]
  have hrow := hp.touch_get d
  rw [← hrow]
  simp

 theorem slackCheck_eq_wipeB (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) (s : State) (hloc : LocInv P s.avail s.loc)
    (ds : List Nat) (hds : ∀ d ∈ ds, d < E.m) (steps : List (Nat × Nat)) (td : Nat) :
    slackCheck P s ds steps td =
      ExecF.wipeB (ExecF.mkPre (ofCols E)) (ofCols E) (toExec E s) ds steps td := by
  have hm : (legacyView P).m = (ExecF.mkPre (ofCols E)).m := hp.m_eq
  have hcov := legacyView_covT E hwf P hp
  have hD : ds.toArray.map (fun e => s.loc.getD e 0) =
      ds.toArray.map (fun e => ExecF.availMask s.avail ((ofCols E).touch.getD e []) 1 0) := by
    apply Array.map_congr_left
    intro e he
    exact loc_eq_availMask _ P hp s hloc e (hds e (by simpa using he))
  unfold slackCheck ExecF.wipeB
  simp only [hD, stepsB_congr _ _ hm hcov, termB_congr _ _ hm hcov,
    toExec, ExecF.mkPre_m, hp.m_eq]
  rfl

 theorem slackCheck_sound (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) (s : State) (hloc : LocInv P s.avail s.loc)
    (ds : List Nat) (hds : ∀ d ∈ ds, d < E.m) (steps : List (Nat × Nat)) (td : Nat)
    (h : slackCheck P s ds steps td = true) :
    Exec.wipeX (ofCols E) (Exec.incOf (ofCols E)) (toExec E s) ds steps td = true := by
  apply ExecF.wipeB_sound _ _ ds steps td hds
  rwa [← slackCheck_eq_wipeB E hwf P hp s hloc ds hds steps td]

#print axioms slackCheck_sound

end CDCert.V3.Native
