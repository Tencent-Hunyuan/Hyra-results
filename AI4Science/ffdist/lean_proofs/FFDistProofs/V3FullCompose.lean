/-
FFDistProofs/V3FullCompose.lean

End-to-end formal soundness theorems for the PL-Compact (`ffdist pl-compact`)
compressed-trace checker, including:
 1. Direct composition from `V3.Native.prepare` + `prepareCuts` + `checkTaskCount`
 into frozen `DistGt` (`execTwoLevelV3_sound`, `execTwoLevelV3Full_sound`,
 `execTwoLevelV3Sym_sound`).
 2. Pure verified outer u64-LE length-prefixed frame stream decoder
 (`readFrameAt`, `checkFramedSlice`, `checkFramedSlice_sound`).
 3. Pure verified parallel-worker interval coverage combiner
 (`intervalsCover`, `intervalsCover_sound`) and full framed-campaign
 soundness (`execTwoLevelV3FramedFull_sound`).
 4. Verified exact-distance witness checker (`checkWitness`, `exactDist_sound`).
-/
import V3NativeEntryProof
import V3NativeCompose
import native_runtime.VerifiedCore

open Matrix

namespace FFDistProofs.V3FullCompose
open CDCert CDCert.Fast CDCert.TwoLevel CDCert.TwoLevel.Exec
open CDCert.V3.Native CDCert.V3.NativeCompose
open V3Runtime.VerifiedCore

/-! ## 1. Connecting `prepare`, `prepareCuts`, and `checkTaskCount` to `CutsSemanticGood` -/

/-- `RepSnap` uniquely determines the semantic `(sel, avail)` pair as `(cutSel, cutAvail)`. -/
theorem repSnap_eq_cutSel_cutAvail (Q : Prepared) (cut : Cut Q)
    (sel avail : Finset (Fin Q.E.n)) (hr : RepSnap Q.E sel avail cut.snap) :
    sel = cutSel Q cut ∧ avail = cutAvail Q cut := by
  constructor
  · ext c
    simp only [cutSel, finsetOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hr.2.2]
    constructor
    · intro hc
      exact ⟨c, hc, rfl⟩
    · rintro ⟨x, hx, hxc⟩
      have : x = c := Fin.ext hxc
      subst x
      exact hx
  · ext c
    simp only [cutAvail, Finset.mem_filter, Finset.mem_univ, true_and]
    have hbyte := hr.1.2.2.2.1 c
    change cut.snap.avail.get! c.val = if c ∈ avail then 1 else 0 at hbyte
    rw [hbyte]
    by_cases hc : c ∈ avail <;> simp [hc]

/-- Successful `prepare` preserves all input fields verbatim. -/
theorem prepare_eq_inputs (E : Cols) (W : Nat) (keys roots : Array Nat)
    (G : List SymW) (out : List (List Nat)) (Q : Prepared)
    (h : prepare E W keys roots G out = some Q) :
    Q.E = E ∧ Q.W = W ∧ Q.keys = keys ∧ Q.roots = roots ∧ Q.G = G ∧ Q.out = out := by
  unfold prepare at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Successful `prepareCuts` extracts the exact frozen prepass body and returns
 canonical cuts whose snapshots are the exact reverse of `st.cuts`. -/
theorem prepareCuts_spec (Q : Prepared) (rootId : Nat) (pre : ByteArray) (fuel : Nat)
    (cuts : List (Cut Q)) (h : prepareCuts Q rootId pre fuel = some cuts) :
    ∃ (pos : Nat) (st : St1),
      prepass1 (ofCols Q.E) Q.W (gArr Q.G) Q.out (pre.extract pos pre.size)
        Q.keys (Q.roots.getD rootId 0) fuel = some st ∧
      cuts.map (·.snap) = st.cuts.reverse := by
  unfold prepareCuts at h
  split at h
  swap
  · contradiction
  split at h
  · contradiction
  rename_i headerRoot pos hrdv
  split at h
  swap
  · contradiction
  split at h
  swap
  · contradiction
  split at h
  swap
  · contradiction
  dsimp only at h
  split at h
  · contradiction
  rename_i st hpre
  obtain rfl := Option.some.inj h
  refine ⟨pos, st, ?_, ?_⟩
  · rw [← Q.matrix_eq]
    exact hpre
  · simp [List.map_map, Function.comp_def]

/-- If every canonical cut returned by `prepareCuts` passes `checkTaskCount`,
 then all snapshots in the underlying frozen prepass satisfy `CutsSemanticGood`. -/
theorem prepareCuts_all_good (Q : Prepared) (rootId : Nat) (pre : ByteArray) (fuel : Nat)
    (cuts : List (Cut Q))
    (hpc : prepareCuts Q rootId pre fuel = some cuts)
    (htasks : ∀ cut ∈ cuts, ∃ data count, checkTaskCount Q cut data fuel = some count) :
    ∃ (body : ByteArray) (st : St1),
      prepass1 (ofCols Q.E) Q.W (gArr Q.G) Q.out body
        Q.keys (Q.roots.getD rootId 0) fuel = some st ∧
      CutsSemanticGood Q.E Q.W Q.G Q.out st.cuts := by
  obtain ⟨pos, st, hpre, hmap⟩ := prepareCuts_spec Q rootId pre fuel cuts hpc
  refine ⟨pre.extract pos pre.size, st, hpre, ?_⟩
  intro s hs sel avail hr _ _
  have hsrev : s ∈ st.cuts.reverse := List.mem_reverse.mpr hs
  rw [← hmap] at hsrev
  obtain ⟨cut, hcut, hsnap⟩ := List.mem_map.mp hsrev
  obtain ⟨data, count, hok⟩ := htasks cut hcut
  have hgood := checkTaskCount_sound Q cut data fuel count hok
  subst hsnap
  obtain ⟨hsel, havail⟩ := repSnap_eq_cutSel_cutAvail Q cut sel avail hr
  rw [hsel, havail]
  exact hgood

/-! ## 2. End-to-end `PL-Compact` (`V3Fast32`) distance theorems -/

/-- **V3-X6**: End-to-end project-and-lift distance lower bound on `R` using
 the executable `PL-Compact` (`prepare`, `prepareCuts`, `checkTaskCount`). -/
theorem execTwoLevelV3_sound
    (R E : Cols) (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ)
    (keys roots : Array ℕ) (G : List SymW) (list : List (List ℕ))
    (Q : Prepared)
    (pre : ℕ → ByteArray) (l2 : List ℕ → ByteArray) (fuel : ℕ)
    (hplan : planOK R E cmap span byCls keys roots G list = true)
    (hprep : prepare E W keys roots G list = some Q)
    (hl1 : ∀ i < roots.size, ∃ cuts,
      prepareCuts Q i (pre i) fuel = some cuts ∧
      ∀ cut ∈ cuts, ∃ data count, checkTaskCount Q cut data fuel = some count)
    (hl2 : ∀ l ∈ list, ∀ w ∈ G,
      l2OK (ofCols R) cmap byCls E.n (imageSorted w.g l) W (l2 (imageSorted w.g l)) fuel = true) :
    R.toMat.DistGt W := by
  obtain ⟨hE, hW, hkeys, hroots, hG, hout⟩ := prepare_eq_inputs E W keys roots G list Q hprep
  have hpre_ex : ∀ i < roots.size, ∃ (body : ByteArray) (st : St1),
      prepass1 (ofCols E) W (gArr G) list body keys (roots.getD i 0) fuel = some st ∧
      CutsSemanticGood E W G list st.cuts := by
    intro i hi
    obtain ⟨cuts, hpc, htasks⟩ := hl1 i hi
    obtain ⟨body, st, hpp, hcg⟩ := prepareCuts_all_good Q i (pre i) fuel cuts hpc htasks
    rw [hE, hW, hkeys, hroots, hG, hout] at hpp
    rw [hE, hW, hG, hout] at hcg
    exact ⟨body, st, hpp, hcg⟩
  choose body pre_spec using hpre_ex
  exact execTwoLevel_semantic R E cmap span byCls W keys roots G list
    (fun i => if hi : i < roots.size then body i hi else ByteArray.empty) l2 fuel
    hplan
    (fun i hi => by
      rw [dif_pos hi]
      exact pre_spec i hi)
    hl2

/-- **V3-X7**: End-to-end project-and-lift distance lower bound on the full DEM `F`
 via checked transfer + `PL-Compact` (`prepare`, `prepareCuts`, `checkTaskCount`). -/
theorem execTwoLevelV3Full_sound
    (F R E : Cols) (kappa : Array ℕ) (P A N : Array (List ℕ))
    (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ)
    (keys roots : Array ℕ) (G : List SymW) (list : List (List ℕ))
    (Q : Prepared)
    (pre : ℕ → ByteArray) (l2 : List ℕ → ByteArray) (fuel : ℕ)
    (htransfer : transferOK F R kappa P A N = true)
    (hplan : planOK R E cmap span byCls keys roots G list = true)
    (hprep : prepare E W keys roots G list = some Q)
    (hl1 : ∀ i < roots.size, ∃ cuts,
      prepareCuts Q i (pre i) fuel = some cuts ∧
      ∀ cut ∈ cuts, ∃ data count, checkTaskCount Q cut data fuel = some count)
    (hl2 : ∀ l ∈ list, ∀ w ∈ G,
      l2OK (ofCols R) cmap byCls E.n (imageSorted w.g l) W (l2 (imageSorted w.g l)) fuel = true) :
    F.toMat.DistGt W :=
  transferOK_sound F R kappa P A N W htransfer
    (execTwoLevelV3_sound R E cmap span byCls W keys roots G list Q pre l2 fuel
      hplan hprep hl1 hl2)

/-- **V3-X8**: End-to-end equivariant DEM-symmetry composition using `PL-Compact`. -/
theorem execTwoLevelV3Sym_sound
    (R E : Cols) (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ)
    (keys roots : Array ℕ) (G GR : List SymW) (list : List (List ℕ))
    (Q : Prepared)
    (pre : ℕ → ByteArray) (l2 : List ℕ → ByteArray) (fuel : ℕ)
    (hplan : planOK R E cmap span byCls keys roots G list = true)
    (hpairs : symPairsOK R E cmap GR G = true)
    (hprep : prepare E W keys roots G list = some Q)
    (hl1 : ∀ i < roots.size, ∃ cuts,
      prepareCuts Q i (pre i) fuel = some cuts ∧
      ∀ cut ∈ cuts, ∃ data count, checkTaskCount Q cut data fuel = some count)
    (hl2 : ∀ l ∈ list, l2OK (ofCols R) cmap byCls E.n l W (l2 l) fuel = true) :
    R.toMat.DistGt W := by
  obtain ⟨hE, hW, hkeys, hroots, hG, hout⟩ := prepare_eq_inputs E W keys roots G list Q hprep
  have hpre_ex : ∀ i < roots.size, ∃ (body : ByteArray) (st : St1),
      prepass1 (ofCols E) W (gArr G) list body keys (roots.getD i 0) fuel = some st ∧
      CutsSemanticGood E W G list st.cuts := by
    intro i hi
    obtain ⟨cuts, hpc, htasks⟩ := hl1 i hi
    obtain ⟨body, st, hpp, hcg⟩ := prepareCuts_all_good Q i (pre i) fuel cuts hpc htasks
    rw [hE, hW, hkeys, hroots, hG, hout] at hpp
    rw [hE, hW, hG, hout] at hcg
    exact ⟨body, st, hpp, hcg⟩
  choose body pre_spec using hpre_ex
  exact execTwoLevelSym_semantic R E cmap span byCls W keys roots G GR list
    (fun i => if hi : i < roots.size then body i hi else ByteArray.empty) l2 fuel
    hplan hpairs
    (fun i hi => by
      rw [dif_pos hi]
      exact pre_spec i hi)
    hl2

/-! ## 3. Pure verified u64-LE outer stream framing (`V3Runtime.VerifiedCore.checkFramedSlice`) -/

theorem checkFramedLoop_sound (Q : Prepared) (cuts : Array (Cut Q)) (stream : ByteArray) (fuel : Nat) :
    ∀ rem idx pos acc total,
      checkFramedLoop Q cuts stream fuel idx rem pos acc = some total →
      ∀ j, idx ≤ j → j < idx + rem →
        ∃ (hj : j < cuts.size) (body : ByteArray) (nodes : Nat),
          checkTaskCount Q cuts[j] body fuel = some nodes := by
  intro rem
  induction rem with
  | zero =>
    intro idx pos acc total _ j hj1 hj2
    omega
  | succ rem ih =>
    intro idx pos acc total h j hj1 hj2
    unfold checkFramedLoop at h
    cases hc : cuts[idx]? with
    | none => simp [hc] at h
    | some cut =>
      simp only [hc] at h
      cases hf : readFrameAt stream pos with
      | none => simp [hf] at h
      | some fp =>
        rcases fp with ⟨body, nextPos⟩
        simp only [hf] at h
        cases ht : checkTaskCount Q cut body fuel with
        | none => simp [ht] at h
        | some nodes =>
          simp only [ht] at h
          by_cases hjeq : j = idx
          · subst hjeq
            have hlt : j < cuts.size := by
              by_contra hge
              have : cuts[j]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hge)
              rw [this] at hc; contradiction
            have hcut : cuts[j] = cut := by
              have hget : cuts[j]? = some cuts[j] := Array.getElem?_eq_getElem hlt
              rw [hget] at hc
              exact Option.some.inj hc
            exact ⟨hlt, body, nodes, hcut ▸ ht⟩
          · exact ih (idx + 1) nextPos (acc + nodes) total h j (by omega) (by omega)

/-- Acceptance of `checkFramedSlice` on `[first, stop)` guarantees a verified
 `checkTaskCount` acceptance (and hence `Good1`) for every cut in `[first, stop)`. -/
theorem checkFramedSlice_sound (Q : Prepared) (cuts : Array (Cut Q)) (first stop : Nat)
    (stream : ByteArray) (fuel total : Nat)
    (h : checkFramedSlice Q cuts first stop stream fuel = some total) :
    ∀ j, first ≤ j → j < stop →
      ∃ (hj : j < cuts.size) (body : ByteArray) (nodes : Nat),
        checkTaskCount Q cuts[j] body fuel = some nodes := by
  unfold checkFramedSlice at h
  split_ifs at h with hbounds
  have hloop := checkFramedLoop_sound Q cuts stream fuel (stop - first) first 0 0 total h
  intro j hj1 hj2
  exact hloop j hj1 (by omega)

/-! ## 4. Pure verified parallel-worker interval coverage combiner (`V3Runtime.VerifiedCore.intervalsCover`) -/

theorem sweepIntervals_sound :
    ∀ (ivs : List (Nat × Nat)) (reached j : Nat),
      reached ≤ j → j < sweepIntervals reached ivs →
      ∃ iv ∈ ivs, iv.1 ≤ j ∧ j < iv.2 := by
  intro ivs
  induction ivs with
  | nil =>
    intro reached j hj1 hj2
    simp [sweepIntervals] at hj2
    omega
  | cons iv rest ih =>
    rcases iv with ⟨a, b⟩
    intro reached j hj1 hj2
    simp only [sweepIntervals] at hj2
    split_ifs at hj2 with ha
    · by_cases hjb : j < max reached b
      · refine ⟨(a, b), List.mem_cons_self .., by omega, ?_⟩
        omega
      · obtain ⟨iv', hmem, h1, h2⟩ := ih (max reached b) j (by omega) hj2
        exact ⟨iv', List.mem_cons_of_mem _ hmem, h1, h2⟩
    · omega

theorem intervalsCover_sound (n : Nat) (ivs : List (Nat × Nat))
    (h : intervalsCover n ivs = true) :
    ∀ j < n, ∃ iv ∈ ivs, iv.1 ≤ j ∧ j < iv.2 := by
  unfold intervalsCover at h
  have hle : n ≤ sweepIntervals 0 (ivs.mergeSort (fun x y => x.1 ≤ y.1)) :=
    of_decide_eq_true h
  intro j hj
  obtain ⟨iv, hmem, h1, h2⟩ :=
    sweepIntervals_sound (ivs.mergeSort (fun x y => x.1 ≤ y.1)) 0 j (Nat.zero_le j) (by omega)
  have hmem' : iv ∈ ivs :=
    (List.Perm.mem_iff (List.mergeSort_perm ivs (fun x y => x.1 ≤ y.1))).mp hmem
  exact ⟨iv, hmem', h1, h2⟩

/-- **V3-X7-Framed (Full Campaign Combiner Theorem)**:
 Combines checked transfer, checked plan, `PL-Compact` preparation,
 canonical prepasses, pure interval-coverage combining across parallel workers,
 pure `u64`-LE framed-stream verification, and L2 lifting blocks directly
 into `F.toMat.DistGt W`. -/
theorem execTwoLevelV3FramedFull_sound
    (F R E : Cols) (kappa : Array ℕ) (P A N : Array (List ℕ))
    (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ)
    (keys roots : Array ℕ) (G : List SymW) (list : List (List ℕ))
    (Q : Prepared)
    (pre : ℕ → ByteArray) (ivs : ℕ → List (Nat × Nat))
    (sliceStream : ℕ → Nat × Nat → ByteArray) (l2 : List ℕ → ByteArray) (fuel : ℕ)
    (htransfer : transferOK F R kappa P A N = true)
    (hplan : planOK R E cmap span byCls keys roots G list = true)
    (hprep : prepare E W keys roots G list = some Q)
    (hl1 : ∀ i < roots.size, ∃ cuts,
      prepareCuts Q i (pre i) fuel = some cuts ∧
      intervalsCover cuts.length (ivs i) = true ∧
      ∀ iv ∈ ivs i, ∃ total,
        checkFramedSlice Q cuts.toArray iv.1 iv.2 (sliceStream i iv) fuel = some total)
    (hl2 : ∀ l ∈ list, ∀ w ∈ G,
      l2OK (ofCols R) cmap byCls E.n (imageSorted w.g l) W (l2 (imageSorted w.g l)) fuel = true) :
    F.toMat.DistGt W := by
  refine execTwoLevelV3Full_sound F R E kappa P A N cmap span byCls W
    keys roots G list Q pre l2 fuel htransfer hplan hprep ?_ hl2
  intro i hi
  obtain ⟨cuts, hpc, hcov, hslices⟩ := hl1 i hi
  refine ⟨cuts, hpc, ?_⟩
  intro cut hcut
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hcut
  obtain ⟨iv, hiv, h1, h2⟩ := intervalsCover_sound cuts.length (ivs i) hcov j hj
  obtain ⟨total, hslice⟩ := hslices iv hiv
  obtain ⟨hj', body, nodes, hok⟩ :=
    checkFramedSlice_sound Q cuts.toArray iv.1 iv.2 (sliceStream i iv) fuel total hslice j h1 h2
  exact ⟨body, nodes, hok⟩

/-! ## 5. Executable exact-distance witness pairing (`ExactDist`) -/

/-- Exact minimum distance `d(M) = d0`: no logical has weight `< d0`, and some logical has weight `d0`. -/
def ExactDist (M : Mat) (d0 : ℕ) : Prop :=
  (∀ x, M.IsLogical x → d0 ≤ wt x) ∧ (∃ x, M.IsLogical x ∧ wt x = d0)

/-- Pairing `M.DistGt W` with any logical error `x` of weight `W + 1` proves `ExactDist M (W + 1)`. -/
theorem exactDist_of_distGt_and_witness (M : Mat) (W : ℕ) (x : Fin M.n → ZMod 2)
    (hlb : M.DistGt W) (hlog : M.IsLogical x) (hwt : wt x = W + 1) :
    ExactDist M (W + 1) :=
  ⟨fun y hy => Nat.succ_le_of_lt (hlb y hy), ⟨x, hlog, hwt⟩⟩

#print axioms execTwoLevelV3_sound
#print axioms execTwoLevelV3Full_sound
#print axioms execTwoLevelV3Sym_sound
#print axioms checkFramedSlice_sound
#print axioms intervalsCover_sound
#print axioms execTwoLevelV3FramedFull_sound
#print axioms exactDist_of_distGt_and_witness

end FFDistProofs.V3FullCompose
