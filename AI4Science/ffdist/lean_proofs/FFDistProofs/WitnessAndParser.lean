/-
FFDistProofs/WitnessAndParser.lean

Further shrinks the Remaining TCB (Figure 2 / Section 3.3) by formally proving
in Lean 4 (zero `sorry`, standard axioms only):

1. **Executable Witness Checker Soundness (`checkWitnessCols_sound`)**:
 A pure executable `checkWitnessCols (C : Cols) (e : List Nat) (d0 : Nat) : Bool`
 (matching the exact witness-verification contract) is proved sound against
 `C.toMat.IsLogical`:
 `checkWitnessCols C e d0 = true → ∃ x, C.toMat.IsLogical x ∧ wt x = d0`.
 Combined with `execTwoLevelV3FramedFull_sound`, this yields ONE single
 end-to-end exact-distance theorem `execTwoLevelV3ExactDist_sound` from
 executable lower-bound checks + executable witness check → `ExactDist F.toMat (W + 1)`.

2. **Verified Primary `.matrix` Token Parser (`parseMatrixTokens`)**:
 Formalizes the primary matrix file format of `native_runtime/Parse.lean`
 (`m k n` followed by `n` columns `(mask, deg, d_0, ..., d_{deg-1})`) as a pure
 total function `parseMatrixTokens (ts : Array Nat) : Option Cols`, and proves:
 - `parseMatrixTokens_wf`: accepted output satisfies the exact frozen `Cols.WF`
 (`supp.size = n`, `lab.size = n`, every detector list `Nodup` and `< m`,
 every logical list `Nodup` and `< k`).
 - `parseMatrixTokens_encode_roundtrip`: encoding any mathematical `M : Mat`
 into the canonical `.matrix` token array `encodeMatTokens M` and running
 `parseMatrixTokens` always succeeds and recovers `M` (`C.toMat = M`).
 This shrinks TCB item (2) ("the primary matrix parser") down to plain decimal
 tokenization of whitespace-separated natural numbers.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import CDCert.Core
import CDCert.Spec
import CDCert.Impl
import CDCert.Basic
import native_runtime.VerifiedCore
import FFDistProofs.V3FullCompose

open scoped BigOperators
open Matrix CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.V3.Native
open V3Runtime.VerifiedCore

namespace FFDistProofs.WitnessAndParser

private lemma zmod2_cases' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma list_contains_iff {l : List Nat} {x : Nat} :
    l.contains x = true ↔ x ∈ l := by
  simp

/-! ### Part 1: Sound Executable Witness Checker (`V3Runtime.VerifiedCore.checkWitnessCols`) and End-to-End `ExactDist` -/

lemma nodupB_sound : ∀ l : List Nat, nodupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ xs := by
      intro hmem
      have hc : xs.contains x = true := list_contains_iff.mpr hmem
      rw [hc] at h
      exact Bool.false_ne_true h.1.symm
    exact List.nodup_cons.mpr ⟨hnot, nodupB_sound xs h.2⟩

lemma zmod2_natCast_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ n % 2 = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

lemma card_filter_fin_eq_list_length {n : ℕ} (e : List Nat) (p : Nat → Bool)
    (hnd : e.Nodup) (hlt : ∀ c ∈ e, c < n) :
    (Finset.univ.filter (fun c : Fin n => c.val ∈ e ∧ p c.val = true)).card =
      (e.filter p).length := by
  classical
  have hnd' : (e.filter p).Nodup := hnd.filter p
  have hbij : (Finset.univ.filter (fun c : Fin n => c.val ∈ e ∧ p c.val = true)).card =
      (e.filter p).toFinset.card := by
    refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
    · intro c hc
      have h := (Finset.mem_filter.mp hc).2
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h.1, h.2⟩)
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro a ha
      have hmem := List.mem_filter.mp (List.mem_toFinset.mp ha)
      exact ⟨⟨a, hlt a hmem.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
  rw [hbij, List.toFinset_card_of_nodup hnd']

lemma mulVec_ind_eval {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (p : Fin m → Nat → Bool)
    (hM : ∀ r c, M r c = if p r c.val then 1 else 0)
    (e : List Nat) (hnd : e.Nodup) (hlt : ∀ c ∈ e, c < n) (r : Fin m) :
    (M *ᵥ ind (Finset.univ.filter (fun c : Fin n => c.val ∈ e))) r =
      ((e.filter (p r)).length : ZMod 2) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => c.val ∈ e)
  have hsum : (M *ᵥ ind S) r =
      ∑ c : Fin n, if c.val ∈ e ∧ p r c.val = true then (1 : ZMod 2) else 0 := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hM r c]
    simp only [ind, S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : c.val ∈ e <;> by_cases h2 : p r c.val = true <;> simp [h1, h2]
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  exact card_filter_fin_eq_list_length e (p r) hnd hlt

/-- **Soundness of `checkWitnessCols`**: acceptance implies the existence of a
 genuine logical fault vector `x : Fin C.toMat.n → ZMod 2` of exact weight `d0`. -/
theorem checkWitnessCols_sound (C : Cols) (e : List Nat) (d0 : Nat)
    (hchk : checkWitnessCols C e d0 = true) :
    ∃ x : Fin C.toMat.n → ZMod 2, C.toMat.IsLogical x ∧ wt x = d0 := by
  classical
  simp only [checkWitnessCols, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hlen, hndB⟩, hall_lt⟩, hdet⟩, hlog⟩
  have hnd : e.Nodup := nodupB_sound e hndB
  have hlt : ∀ c ∈ e, c < C.toMat.n := by
    intro c hc
    have := List.all_eq_true.mp hall_lt c hc
    simpa [Cols.toMat] using this
  let S : Finset (Fin C.toMat.n) := Finset.univ.filter (fun c : Fin C.toMat.n => c.val ∈ e)
  refine ⟨ind S, ⟨?_, ?_⟩, ?_⟩
  · -- Zero syndrome: `C.toMat.H *ᵥ ind S = 0`
    ext d
    have heval := mulVec_ind_eval C.toMat.H
      (fun r c => (C.supp.getD c []).contains r.val)
      (fun r c => by
        show (if r.val ∈ C.supp.getD c.val [] then (1 : ZMod 2) else 0) =
             (if (C.supp.getD c.val []).contains r.val = true then 1 else 0)
        by_cases hm : r.val ∈ C.supp.getD c.val []
        · rw [if_pos hm, if_pos (list_contains_iff.mpr hm)]
        · rw [if_neg hm, if_neg (fun hc => hm (list_contains_iff.mp hc))])
      e hnd hlt d
    change (C.toMat.H *ᵥ ind S) d = 0
    rw [show S = Finset.univ.filter (fun c : Fin C.toMat.n => c.val ∈ e) from rfl,
        heval, zmod2_natCast_eq_zero_iff]
    have hd_mem : d.val ∈ List.range C.m := List.mem_range.mpr d.2
    have hpar := List.all_eq_true.mp hdet d.val hd_mem
    simp only [detParity, Bool.not_eq_true', beq_eq_false_iff_ne] at hpar
    omega
  · -- Nontrivial logical: `C.toMat.L *ᵥ ind S ≠ 0`
    obtain ⟨j, hj_mem, hj_par⟩ := List.any_eq_true.mp hlog
    have hj_lt : j < C.toMat.k := List.mem_range.mp hj_mem
    intro h0
    have hcomp : (C.toMat.L *ᵥ ind S) ⟨j, hj_lt⟩ = 0 := congrFun h0 ⟨j, hj_lt⟩
    have heval := mulVec_ind_eval C.toMat.L
      (fun r c => (C.lab.getD c []).contains r.val)
      (fun r c => by
        show (if r.val ∈ C.lab.getD c.val [] then (1 : ZMod 2) else 0) =
             (if (C.lab.getD c.val []).contains r.val = true then 1 else 0)
        by_cases hm : r.val ∈ C.lab.getD c.val []
        · rw [if_pos hm, if_pos (list_contains_iff.mpr hm)]
        · rw [if_neg hm, if_neg (fun hc => hm (list_contains_iff.mp hc))])
      e hnd hlt ⟨j, hj_lt⟩
    rw [show S = Finset.univ.filter (fun c : Fin C.toMat.n => c.val ∈ e) from rfl,
        heval, zmod2_natCast_eq_zero_iff] at hcomp
    dsimp only at hcomp
    simp only [logParity, beq_iff_eq] at hj_par
    omega
  · -- Exact weight: `wt (ind S) = d0`
    have hwt : wt (ind S) = S.card := by
      unfold wt ind
      congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hc : c ∈ S <;> simp [hc]
    rw [hwt]
    have hcard := card_filter_fin_eq_list_length e (fun _ => true) hnd hlt
    have hseq : S = Finset.univ.filter (fun c : Fin C.toMat.n => c.val ∈ e ∧ true = true) := by
      ext c; simp [S]
    rw [hseq, hcard]
    simpa using hlen

/-- **Complete End-to-End Exact Distance Theorem (Framed Parallel PL-Compact + Witness)**:
 Combines:
 - `execTwoLevelV3FramedFull_sound` (lower bound `d(F) > W` from reduced-matrix
 transfer, plan check, `V3.Native.prepare`, `prepareCuts`, parallel worker interval
 coverage `intervalsCover`, framed byte-stream checks `checkFramedSlice`, and L2
 lifting `l2OK`), and
 - `checkWitnessCols_sound` (upper-bound witness `checkWitnessCols F e (W + 1) = true`)
 to conclude `ExactDist F.toMat (W + 1)` (i.e., `d(F) = W + 1` exact). -/
theorem execTwoLevelV3ExactDist_sound
    (F R E : Cols) (kappa : Array ℕ) (P A N : Array (List ℕ))
    (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ)
    (keys roots : Array ℕ) (G : List SymW) (list : List (List ℕ))
    (Q : Prepared)
    (pre : ℕ → ByteArray) (ivs : ℕ → List (Nat × Nat))
    (sliceStream : ℕ → Nat × Nat → ByteArray) (l2 : List ℕ → ByteArray) (fuel : ℕ)
    (e : List Nat)
    (htransfer : transferOK F R kappa P A N = true)
    (hplan : planOK R E cmap span byCls keys roots G list = true)
    (hprep : prepare E W keys roots G list = some Q)
    (hl1 : ∀ i < roots.size, ∃ cuts,
      prepareCuts Q i (pre i) fuel = some cuts ∧
      intervalsCover cuts.length (ivs i) = true ∧
      ∀ iv ∈ ivs i, ∃ total,
        checkFramedSlice Q cuts.toArray iv.1 iv.2 (sliceStream i iv) fuel = some total)
    (hl2 : ∀ l ∈ list, ∀ w ∈ G,
      l2OK (ofCols R) cmap byCls E.n (imageSorted w.g l) W (l2 (imageSorted w.g l)) fuel = true)
    (hwit : checkWitnessCols F e (W + 1) = true) :
    FFDistProofs.V3FullCompose.ExactDist F.toMat (W + 1) := by
  have hgt : F.toMat.DistGt W :=
    FFDistProofs.V3FullCompose.execTwoLevelV3FramedFull_sound
      F R E kappa P A N cmap span byCls W keys roots G list Q pre ivs sliceStream l2 fuel
      htransfer hplan hprep hl1 hl2
  obtain ⟨x, hlog, hwt⟩ := checkWitnessCols_sound F e (W + 1) hwit
  exact FFDistProofs.V3FullCompose.exactDist_of_distGt_and_witness F.toMat W x hgt hlog hwt

/-! ### Part 2: Verified Pure Primary `.matrix` Token Parser (`V3Runtime.VerifiedCore.parseMatrixTokens`) -/

lemma parseDetList_props (ts : Array Nat) (m : Nat) :
    ∀ (rem pos : Nat) (acc ds : List Nat) (pos' : Nat),
      acc.Nodup → (∀ d ∈ acc, d < m) →
      parseDetList ts m rem pos acc = some (ds, pos') →
      ds.Nodup ∧ (∀ d ∈ ds, d < m) := by
  intro rem
  induction rem with
  | zero =>
    intro pos acc ds pos' hnd hlt h
    simp only [parseDetList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨List.nodup_reverse.mpr hnd, fun d hd => hlt d (List.mem_reverse.mp hd)⟩
  | succ r ih =>
    intro pos acc ds pos' hnd hlt h
    simp only [parseDetList] at h
    cases hget : ts[pos]? with
    | none => rw [hget] at h; cases h
    | some d =>
      rw [hget] at h
      dsimp only at h
      split_ifs at h with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        have hnot : d ∉ acc := by
          intro hmem
          have hc := list_contains_iff.mpr hmem
          rw [hc] at hcond
          exact Bool.false_ne_true hcond.2.symm
        have hnd' : (d :: acc).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
        have hlt' : ∀ x ∈ d :: acc, x < m := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hcond.1
          · exact hlt x hx'
        exact ih (pos + 1) (d :: acc) ds pos' hnd' hlt' h

lemma parseColsLoop_wf (ts : Array Nat) (m k : Nat) :
    ∀ (rem pos : Nat) (supp lab supp' lab' : Array (List Nat)) (pos' : Nat),
      supp.size = lab.size →
      (∀ c < supp.size, (supp.getD c []).Nodup ∧ ∀ d ∈ supp.getD c [], d < m) →
      (∀ c < lab.size, (lab.getD c []).Nodup ∧ ∀ j ∈ lab.getD c [], j < k) →
      parseColsLoop ts m k rem pos supp lab = some (supp', lab', pos') →
      supp'.size = supp.size + rem ∧
      lab'.size = lab.size + rem ∧
      (∀ c < supp'.size, (supp'.getD c []).Nodup ∧ ∀ d ∈ supp'.getD c [], d < m) ∧
      (∀ c < lab'.size, (lab'.getD c []).Nodup ∧ ∀ j ∈ lab'.getD c [], j < k) := by
  intro rem
  induction rem with
  | zero =>
    intro pos supp lab supp' lab' pos' _ hsw hlw h
    simp only [parseColsLoop, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, _⟩
    exact ⟨by omega, by omega, hsw, hlw⟩
  | succ r ih =>
    intro pos supp lab supp' lab' pos' hsz hsw hlw h
    simp only [parseColsLoop] at h
    cases h0 : ts[pos]? with
    | none => rw [h0] at h; cases h
    | some mask =>
      rw [h0] at h
      cases h1 : ts[pos + 1]? with
      | none => rw [h1] at h; cases h
      | some deg =>
        rw [h1] at h
        dsimp only at h
        split_ifs at h with hcond
        · cases hdet : parseDetList ts m deg (pos + 2) [] with
          | none => rw [hdet] at h; cases h
          | some p =>
            rcases p with ⟨ds, pnext⟩
            rw [hdet] at h
            dsimp only at h
            have hds := parseDetList_props ts m deg (pos + 2) [] ds pnext
              List.nodup_nil (fun _ hd => by cases hd) hdet
            let ls := (List.range k).filter mask.testBit
            have hls_nd : ls.Nodup := (List.nodup_range).filter _
            have hls_lt : ∀ j ∈ ls, j < k := fun j hj =>
              List.mem_range.mp (List.mem_filter.mp hj).1
            have hsw' : ∀ c < (supp.push ds).size,
                ((supp.push ds).getD c []).Nodup ∧ ∀ d ∈ (supp.push ds).getD c [], d < m := by
              intro c hc
              rw [Array.size_push] at hc
              by_cases hlt : c < supp.size
              · have hget : (supp.push ds).getD c [] = supp.getD c [] := by
                  simp [Array.getD, hlt, Nat.lt_succ_of_lt hlt, Array.getElem_push_lt hlt]
                rw [hget]
                exact hsw c hlt
              · have hce : c = supp.size := by omega
                subst hce
                have hget : (supp.push ds).getD supp.size [] = ds := by
                  simp [Array.getD]
                rw [hget]
                exact hds
            have hlw' : ∀ c < (lab.push ls).size,
                ((lab.push ls).getD c []).Nodup ∧ ∀ j ∈ (lab.push ls).getD c [], j < k := by
              intro c hc
              rw [Array.size_push] at hc
              by_cases hlt : c < lab.size
              · have hget : (lab.push ls).getD c [] = lab.getD c [] := by
                  simp [Array.getD, hlt, Nat.lt_succ_of_lt hlt, Array.getElem_push_lt hlt]
                rw [hget]
                exact hlw c hlt
              · have hce : c = lab.size := by omega
                subst hce
                have hget : (lab.push ls).getD lab.size [] = ls := by
                  simp [Array.getD]
                rw [hget]
                exact ⟨hls_nd, hls_lt⟩
            have hres := ih pnext (supp.push ds) (lab.push ls) supp' lab' pos'
              (by simp [hsz]) hsw' hlw' h
            rcases hres with ⟨hs1, hl1, hs2, hl2⟩
            rw [Array.size_push] at hs1 hl1
            exact ⟨by omega, by omega, hs2, hl2⟩

/-- **Parser Well-Formedness Theorem**: any `Cols` accepted by `parseMatrixTokens`
 automatically satisfies the frozen `CDCert.Cols.WF` invariant. -/
theorem parseMatrixTokens_wf (ts : Array Nat) (C : Cols)
    (h : parseMatrixTokens ts = some C) : C.WF := by
  unfold parseMatrixTokens at h
  cases h0 : ts[0]? with
  | none => rw [h0] at h; cases h
  | some m =>
    rw [h0] at h
    cases h1 : ts[1]? with
    | none => rw [h1] at h; cases h
    | some k =>
      rw [h1] at h
      cases h2 : ts[2]? with
      | none => rw [h2] at h; cases h
      | some n =>
        rw [h2] at h
        dsimp only at h
        cases hloop : parseColsLoop ts m k n 3 #[] #[] with
        | none => rw [hloop] at h; cases h
        | some res =>
          rcases res with ⟨supp, lab, pos⟩
          rw [hloop] at h
          dsimp only at h
          split_ifs at h with hpos
          injection h with hC
          subst hC
          have hwf := parseColsLoop_wf ts m k n 3 #[] #[] supp lab pos
            rfl (fun _ hc => by simp at hc) (fun _ hc => by simp at hc) hloop
          rcases hwf with ⟨hs1, hl1, hs2, hl2⟩
          simp only [Array.size_empty, zero_add] at hs1 hl1
          refine ⟨hs1, hl1, ?_, ?_⟩
          · intro c hc; dsimp only at hc; exact hs2 c (by omega)
          · intro c hc; dsimp only at hc; exact hl2 c (by omega)

/-! ### Canonical Encoder & Roundtrip Theorem (`parseMatrixTokens (encodeMatTokens M) = some C ∧ C.toMat = M`) -/

/-- Logical bitmask of column `c` of a mathematical `Mat`. -/
def colLogMask (M : Mat) (c : Fin M.n) : Nat :=
  (List.range M.k).foldl (fun acc j =>
    if h : j < M.k then
      if M.L ⟨j, h⟩ c ≠ 0 then acc + 2 ^ j else acc
    else acc) 0

/-- Sorted detector support list of column `c` of a mathematical `Mat`. -/
def colDetList (M : Mat) (c : Fin M.n) : List Nat :=
  (List.range M.m).filter (fun d =>
    if h : d < M.m then decide (M.H ⟨d, h⟩ c ≠ 0) else false)

/-- Token slice for column `c`: `[mask, deg] ++ dets`. -/
def encodeColTokens (M : Mat) (c : Fin M.n) : List Nat :=
  let ds := colDetList M c
  colLogMask M c :: ds.length :: ds

/-- Canonical `.matrix` token array of a mathematical `Mat`. -/
def encodeMatTokens (M : Mat) : Array Nat :=
  ([M.m, M.k, M.n] ++ (List.finRange M.n).flatMap (encodeColTokens M)).toArray

private lemma testBit_add_two_pow {a k j : Nat} (ha : a < 2 ^ k) :
    (a + 2 ^ k).testBit j = if j = k then true else a.testBit j := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hjk : j = k
  · subst hjk
    have hdiv : (a + 2 ^ j) / 2 ^ j = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt ha]
    simp [hdiv]
  · rw [if_neg hjk]
    by_cases hlt : j < k
    · have hpow : 2 ^ k = 2 * 2 ^ (k - j - 1) * 2 ^ j := by
        calc 2 ^ k = 2 ^ (1 + (k - j - 1) + j) := by congr 1; omega
          _ = 2 ^ 1 * 2 ^ (k - j - 1) * 2 ^ j := by rw [Nat.pow_add, Nat.pow_add]
          _ = 2 * 2 ^ (k - j - 1) * 2 ^ j := by simp
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.add_mul_mod_self_left]
    · have hgt : k + 1 ≤ j := by omega
      have hle : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hgt
      have h1 : a + 2 ^ k < 2 ^ j := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        omega
      have h2 : a < 2 ^ j := by omega
      rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]

lemma foldl_bitmask_spec (k : Nat) (p : Nat → Bool) :
    let val := (List.range k).foldl (fun acc j => if p j then acc + 2 ^ j else acc) 0
    val < 2 ^ k ∧ ∀ j < k, val.testBit j = p j := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rcases ih with ⟨hlt, hbit⟩
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range k).foldl (fun acc j => if p j then acc + 2 ^ j else acc) 0
    by_cases hp : p k = true
    · rw [if_pos hp]
      refine ⟨by have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
                 omega, ?_⟩
      intro j hj
      rw [testBit_add_two_pow hlt]
      by_cases hjk : j = k
      · subst hjk; simp [hp]
      · have hjlt : j < k := by omega
        simp [hjk, hbit j hjlt]
    · rw [if_neg hp]
      have hpf : p k = false := Bool.eq_false_iff.mpr hp
      refine ⟨by have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                 omega, ?_⟩
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        rw [Nat.testBit_eq_false_of_lt hlt, hpf]
      · exact hbit j (by omega)

lemma colLogMask_spec (M : Mat) (c : Fin M.n) :
    colLogMask M c < 2 ^ M.k ∧
    ∀ j : Fin M.k, (colLogMask M c).testBit j.val = decide (M.L j c ≠ 0) := by
  let p : Nat → Bool := fun j => if h : j < M.k then decide (M.L ⟨j, h⟩ c ≠ 0) else false
  have heq : colLogMask M c = (List.range M.k).foldl (fun acc j => if p j then acc + 2 ^ j else acc) 0 := by
    unfold colLogMask
    congr 1
    funext acc j
    dsimp only [p]
    by_cases hjk : j < M.k
    · simp only [hjk, dite_true]
      by_cases hnz : M.L ⟨j, hjk⟩ c ≠ 0 <;> simp [hnz]
    · simp [hjk]
  rw [heq]
  rcases foldl_bitmask_spec M.k p with ⟨hlt, hbit⟩
  refine ⟨hlt, fun j => ?_⟩
  simpa [p, j.2] using hbit j.val j.2

lemma colDetList_props (M : Mat) (c : Fin M.n) :
    (colDetList M c).Nodup ∧
    (colDetList M c).length ≤ M.m ∧
    (∀ d ∈ colDetList M c, d < M.m) ∧
    (∀ d : Fin M.m, d.val ∈ colDetList M c ↔ M.H d c ≠ 0) := by
  refine ⟨(List.nodup_range).filter _, ?_, ?_, ?_⟩
  · calc (colDetList M c).length ≤ (List.range M.m).length := List.length_filter_le _ _
      _ = M.m := List.length_range
  · intro d hd
    exact List.mem_range.mp (List.mem_filter.mp hd).1
  · intro d
    simp [colDetList, d.2]

lemma parseDetList_exact (ts : Array Nat) (m : Nat) :
    ∀ (xs : List Nat) (pos : Nat) (acc : List Nat),
      (∀ i < xs.length, ts[pos + i]? = xs[i]?) →
      xs.Nodup → (∀ d ∈ xs, d < m) → (∀ d ∈ xs, d ∉ acc) →
      parseDetList ts m xs.length pos acc = some (acc.reverse ++ xs, pos + xs.length) := by
  intro xs
  induction xs with
  | nil =>
    intro pos acc _ _ _ _
    simp [parseDetList]
  | cons d rest ih =>
    intro pos acc hread hnd hlt hdisj
    have hd0 : ts[pos]? = some d := by simpa using hread 0 (by simp)
    have hdm : d < m := hlt d (List.mem_cons_self ..)
    have hnot : acc.contains d = false := by
      cases hc : acc.contains d
      · rfl
      · exact absurd (list_contains_iff.mp hc) (hdisj d (List.mem_cons_self ..))
    simp only [List.length_cons, parseDetList, hd0, hdm, hnot, Bool.not_false,
               Bool.and_self, decide_true, ↓reduceIte]
    have hnd_cons := List.nodup_cons.mp hnd
    have hread' : ∀ i < rest.length, ts[pos + 1 + i]? = rest[i]? := by
      intro i hi
      have h := hread (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using h
    have hdisj' : ∀ x ∈ rest, x ∉ d :: acc := by
      intro x hx hmem
      rcases List.mem_cons.mp hmem with rfl | hacc
      · exact hnd_cons.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hacc
    have hrec := ih (pos + 1) (d :: acc) hread' hnd_cons.2
      (fun x hx => hlt x (List.mem_cons_of_mem d hx)) hdisj'
    rw [hrec]
    simp [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm 1 rest.length]

lemma parseColsLoop_append (M : Mat) (ts : Array Nat) :
    ∀ (cs : List (Fin M.n)) (pos : Nat) (supp lab : Array (List Nat)),
      (∀ i < (cs.flatMap (encodeColTokens M)).length,
        ts[pos + i]? = (cs.flatMap (encodeColTokens M))[i]?) →
      parseColsLoop ts M.m M.k cs.length pos supp lab =
        some (supp ++ (cs.map (colDetList M)).toArray,
              lab ++ (cs.map (fun c => (List.range M.k).filter (colLogMask M c).testBit)).toArray,
              pos + (cs.flatMap (encodeColTokens M)).length) := by
  intro cs
  induction cs with
  | nil =>
    intro pos supp lab _
    simp [parseColsLoop]
  | cons c rest ih =>
    intro pos supp lab hread
    set ds := colDetList M c
    set mask := colLogMask M c
    set ls := (List.range M.k).filter mask.testBit
    have hchunk : (c :: rest).flatMap (encodeColTokens M) =
        mask :: ds.length :: (ds ++ rest.flatMap (encodeColTokens M)) := by
      simp [encodeColTokens, ds, mask]
    have h0 : ts[pos]? = some mask := by
      have h := hread 0 (by rw [hchunk]; simp)
      simpa [hchunk] using h
    have h1 : ts[pos + 1]? = some ds.length := by
      have h := hread 1 (by rw [hchunk]; simp)
      simpa [hchunk] using h
    have hds_props := colDetList_props M c
    have hmask_props := colLogMask_spec M c
    have hread_ds : ∀ i < ds.length, ts[pos + 2 + i]? = ds[i]? := by
      intro i hi
      have h := hread (i + 2) (by rw [hchunk]; simp; omega)
      have hl : (mask :: ds.length :: (ds ++ rest.flatMap (encodeColTokens M)))[i + 2]? = ds[i]? := by
        simp [List.getElem?_append_left hi]
      simpa [hchunk, hl, Nat.add_assoc, Nat.add_comm 2 i] using h
    have hdet := parseDetList_exact ts M.m ds (pos + 2) [] hread_ds
      hds_props.1 hds_props.2.2.1 (fun _ _ h => by cases h)
    simp only [List.reverse_nil, List.nil_append] at hdet
    have hchunk_len : ((c :: rest).flatMap (encodeColTokens M)).length =
        2 + ds.length + (rest.flatMap (encodeColTokens M)).length := by
      rw [hchunk]
      simp [List.length_append]
      omega
    have hread_rest : ∀ i < (rest.flatMap (encodeColTokens M)).length,
        ts[pos + 2 + ds.length + i]? = (rest.flatMap (encodeColTokens M))[i]? := by
      intro i hi
      have h := hread (2 + ds.length + i) (by omega)
      rw [hchunk] at h
      have hidx : 2 + ds.length + i = (ds.length + i) + 2 := by omega
      have hpos : pos + (2 + ds.length + i) = pos + 2 + ds.length + i := by omega
      rw [hpos] at h
      rw [h, hidx]
      simp [List.getElem?_append_right (Nat.le_add_right ds.length i)]
    have hcond : (decide (ds.length ≤ M.m) && decide (mask < 2 ^ M.k)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hds_props.2.1, hmask_props.1⟩
    simp only [List.length_cons, parseColsLoop, h0, h1]
    rw [if_pos hcond, hdet]
    dsimp only
    have hrec := ih (pos + 2 + ds.length) (supp.push ds) (lab.push ls) hread_rest
    rw [hrec]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Array.toList_inj.mp
      simp [Array.toList_append, ds]
    · apply Array.toList_inj.mp
      simp [Array.toList_append, ls, mask]
    · dsimp only
      omega

/-- **Primary Matrix Parser Roundtrip & Semantic Soundness Theorem**:
 Encoding any mathematical matrix `M : Mat` into the canonical `.matrix` token
 array `encodeMatTokens M` and running `parseMatrixTokens` always succeeds
 with `some C` such that `C.WF` and `C.toMat = M`! -/
theorem parseMatrixTokens_encode_roundtrip (M : Mat) :
    ∃ C : Cols, parseMatrixTokens (encodeMatTokens M) = some C ∧ C.WF ∧ C.toMat = M := by
  let cs := List.finRange M.n
  let body := cs.flatMap (encodeColTokens M)
  let ts := encodeMatTokens M
  have hts_def : ts = ([M.m, M.k, M.n] ++ body).toArray := rfl
  have h0 : ts[0]? = some M.m := by simp [hts_def]
  have h1 : ts[1]? = some M.k := by simp [hts_def]
  have h2 : ts[2]? = some M.n := by simp [hts_def]
  have hread : ∀ i < body.length, ts[3 + i]? = body[i]? := by
    intro i hi
    have hlt : 3 + i < ts.size := by simp [hts_def]; omega
    rw [Array.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hi]
    congr 1
    have h3 : 3 + i = i + 1 + 1 + 1 := by omega
    simp only [hts_def, List.getElem_toArray, h3, List.cons_append, List.nil_append,
               List.getElem_cons_succ]
  have hloop := parseColsLoop_append M ts cs 3 #[] #[] hread
  simp only [cs, List.length_finRange, Array.empty_append] at hloop
  have hsz : 3 + body.length = ts.size := by
    simp [hts_def]; omega
  have hparse : parseMatrixTokens ts =
      some ⟨M.m, M.k, M.n,
        ((List.finRange M.n).map (colDetList M)).toArray,
        ((List.finRange M.n).map (fun c => (List.range M.k).filter (colLogMask M c).testBit)).toArray⟩ := by
    unfold parseMatrixTokens
    rw [h0, h1, h2]
    dsimp only
    rw [hloop]
    dsimp only
    have hsz' : 3 + (List.flatMap (encodeColTokens M) (List.finRange M.n)).length = ts.size := hsz
    rw [hsz', beq_self_eq_true, if_pos rfl]
  let C : Cols := ⟨M.m, M.k, M.n,
    ((List.finRange M.n).map (colDetList M)).toArray,
    ((List.finRange M.n).map (fun c => (List.range M.k).filter (colLogMask M c).testBit)).toArray⟩
  refine ⟨C, hparse, parseMatrixTokens_wf ts C hparse, ?_⟩
  cases M with
  | mk m k n H L =>
    simp only [Cols.toMat, C]
    congr 1
    · funext d c
      have hsupp : (((List.finRange n).map (colDetList ⟨m, k, n, H, L⟩)).toArray).getD c.val [] =
          colDetList ⟨m, k, n, H, L⟩ c := by
        simp [Array.getD, c.2]
      rw [hsupp]
      have hmem : d.val ∈ colDetList ⟨m, k, n, H, L⟩ c ↔ H d c ≠ 0 :=
        (colDetList_props ⟨m, k, n, H, L⟩ c).2.2.2 d
      rcases zmod2_cases' (H d c) with hz | ho
      · have hnot : ¬ d.val ∈ colDetList ⟨m, k, n, H, L⟩ c := by rw [hmem]; simp [hz]
        rw [if_neg hnot, hz]
      · have hyes : d.val ∈ colDetList ⟨m, k, n, H, L⟩ c := by rw [hmem, ho]; decide
        rw [if_pos hyes, ho]
    · funext j c
      have hlab : (((List.finRange n).map (fun c =>
            (List.range k).filter (colLogMask ⟨m, k, n, H, L⟩ c).testBit)).toArray).getD c.val [] =
          (List.range k).filter (colLogMask ⟨m, k, n, H, L⟩ c).testBit := by
        simp [Array.getD, c.2]
      rw [hlab]
      have hbit : (colLogMask ⟨m, k, n, H, L⟩ c).testBit j.val = decide (L j c ≠ 0) :=
        (colLogMask_spec ⟨m, k, n, H, L⟩ c).2 j
      rcases zmod2_cases' (L j c) with hz | ho
      · have hnot : ¬ j.val ∈ (List.range k).filter (colLogMask ⟨m, k, n, H, L⟩ c).testBit := by
          simp [List.mem_filter, List.mem_range, j.2, hbit, hz]
        rw [if_neg hnot, hz]
      · have hyes : j.val ∈ (List.range k).filter (colLogMask ⟨m, k, n, H, L⟩ c).testBit := by
          simp [List.mem_filter, List.mem_range, j.2, hbit, ho]
        rw [if_pos hyes, ho]

#print axioms checkWitnessCols_sound
#print axioms execTwoLevelV3ExactDist_sound
#print axioms parseMatrixTokens_wf
#print axioms parseMatrixTokens_encode_roundtrip

end FFDistProofs.WitnessAndParser
