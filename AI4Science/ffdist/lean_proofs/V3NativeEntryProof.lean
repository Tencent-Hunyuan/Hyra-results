import V3NativeEntry
import V3NativeNodeProof
import V3NativeLeafProof
import V3Fast32NodeProof
import V3Fast32LeafProof
import V3Fast32DirectProof
import TwoLevel.ExecCompose

namespace CDCert.V3.Native
open CDCert CDCert.Fast CDCert.TwoLevel

 theorem prepared_wf (Q : Prepared) : Q.P.WF (ofCols Q.E) := by
  rw [Q.pre_eq, Q.matrix_eq]
  exact mkPre_ofCols_wf Q.E Q.wf

/-- The semantic selected set is fully determined by the canonical snapshot. -/
def cutSel (Q : Prepared) (cut : Cut Q) : Finset (Fin Q.E.n) :=
  finsetOf Q.E.n cut.snap.chosen

/-- The semantic free set is fully determined by the canonical snapshot. -/
def cutAvail (Q : Prepared) (cut : Cut Q) : Finset (Fin Q.E.n) :=
  Finset.univ.filter (fun c => cut.snap.avail.get! c.val = 1)

 theorem cut_rep_exists (Q : Prepared) (cut : Cut Q) :
    ∃ sel avail, RepSnap Q.E sel avail cut.snap ∧ Disjoint sel avail ∧ sel.Nonempty := by
  obtain ⟨data, fuel, st, hpre, hmem⟩ := cut.genuine
  rw [Q.matrix_eq] at hpre
  change Exec.prepass1 (ofCols Q.E) Q.W (gArr Q.G) Q.out data Q.keys
    (Q.roots.getD cut.rootId 0) fuel = some st at hpre
  unfold Exec.prepass1 at hpre
  split at hpre
  · contradiction
  rename_i st' hnode
  split_ifs at hpre
  obtain rfl := Option.some.inj hpre
  let root : Fin Q.E.n := ⟨Q.roots.getD cut.rootId 0, cut.root_lt⟩
  have hroot := rep1_root Q.E Q.wf Q.keys root
  have hdis := disjoint_rootAvail (M := Q.E.toMat) (fun c => Q.keys.getD c.val 0) root
  have hcut := stmt_cutRep Q.E Q.W Q.G Q.out data true fuel {root}
    (Q.E.toMat.rootAvail (fun c => Q.keys.getD c.val 0) root)
    (Exec.rootSt1 (ofCols Q.E) Q.keys root.val) st' Q.wf hdis
    (Finset.singleton_nonempty root) hroot hnode cut.snap hmem
  rcases hcut with hcut | hcut
  · have hempty : (Exec.rootSt1 (ofCols Q.E) Q.keys root.val).cuts = [] := rfl
    rw [hempty] at hcut
    contradiction
  · exact hcut

 theorem cut_rep (Q : Prepared) (cut : Cut Q) :
    RepSnap Q.E (cutSel Q cut) (cutAvail Q cut) cut.snap ∧
      Disjoint (cutSel Q cut) (cutAvail Q cut) ∧ (cutSel Q cut).Nonempty := by
  obtain ⟨sel, avail, hr, hdis, hne⟩ := cut_rep_exists Q cut
  have hsel : cutSel Q cut = sel := by
    ext c
    simp only [cutSel, finsetOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hr.2.2]
    constructor
    · rintro ⟨x, hx, hxc⟩
      have : x = c := Fin.ext hxc
      subst x
      exact hx
    · intro hc
      exact ⟨c, hc, rfl⟩
  have havail : cutAvail Q cut = avail := by
    ext c
    simp only [cutAvail, Finset.mem_filter, Finset.mem_univ, true_and]
    have hbyte := hr.1.2.2.2.1 c
    change cut.snap.avail.get! c.val = if c ∈ avail then 1 else 0 at hbyte
    rw [hbyte]
    by_cases hc : c ∈ avail <;> simp [hc]
  rw [hsel, havail]
  exact ⟨hr, hdis, hne⟩

/-- Successful header parsing binds the orbit-root position and leaves a
 nonempty node stream inside the checked body. -/
 theorem taskStart_root_and_bounds (Q : Prepared) (cut : Cut Q) (data : ByteArray)
    (pos : Nat) (h : taskStart Q cut data = some pos) :
    readU16 data 4 = cut.rootId ∧ pos < data.size := by
  unfold taskStart at h
  split at h
  swap
  · contradiction
  rename_i hheader
  simp only [Bool.and_eq_true, beq_iff_eq] at hheader
  have hroot : readU16 data 4 = cut.rootId := hheader.2
  dsimp only at h
  split at h
  swap
  · contradiction
  split at h
  swap
  · contradiction
  rename_i hstop
  split at h
  swap
  · contradiction
  exact ⟨hroot, Option.some.inj h ▸ hstop⟩

/-- Exact agreement of the two public result forms, by definition. -/
 theorem checkTask_eq_isSome (Q : Prepared) (cut : Cut Q) (data : ByteArray) (fuel : Nat) :
    checkTask Q cut data fuel = (checkTaskCount Q cut data fuel).isSome := rfl

/-- An accepted public counted task establishes Good1 for the concrete sets
 determined by its internally checked canonical cut. No representation,
 preprocessing, permutation or leaf-soundness premise is supplied by callers. -/
 theorem checkTaskCountNat_sound (Q : Prepared) (cut : Cut Q) (data : ByteArray)
    (fuel count : Nat) (h : checkTaskCountNat Q cut data fuel = some count) :
    Good1 Q.E.toMat Q.W (permsOf Q.E.n Q.G) (listSet Q.E.n Q.out)
      (cutSel Q cut) (cutAvail Q cut) := by
  have hp := prepared_wf Q
  obtain ⟨hr, hdis, hne⟩ := cut_rep Q cut
  have hperm : ∀ g ∈ Q.G, permOK Q.E.n g.g g.gi = true :=
    fun g hg => List.all_eq_true.mp Q.permutations g hg
  have hleaf := leaf_sound Q.E Q.wf Q.P hp Q.W Q.G Q.out data hperm
  unfold checkTaskCountNat at h
  split at h
  swap
  · contradiction
  split at h
  · contradiction
  rename_i pos hstart
  simp only [Q.matrix_eq] at h
  split at h
  swap
  · contradiction
  rename_i hok
  simp only [Bool.and_eq_true] at hok
  have hok' := hok.1
  have hi := setPos_inv Q.E Q.P (initState (ofCols Q.E) Q.P cut.snap) pos
    (initState_inv Q.E Q.P cut.snap (cutSel Q cut) (cutAvail Q cut) hr)
  have hn := node_main Q.E Q.P Q.W (permsOf Q.E.n Q.G) (listSet Q.E.n Q.out)
    data (leaf (ofCols Q.E) Q.P Q.W (gArr Q.G) Q.out data) Q.wf hp hleaf
    fuel cut.snap.chosen.length (cutSel Q cut) (cutAvail Q cut)
    (setPos pos (initState (ofCols Q.E) Q.P cut.snap)) _ hdis hne hi rfl rfl hok'
  exact hn.2.2

/-- The packed result is justified directly from the canonical cut and its
 checked compressed tables. The native state exists only inside the proof. -/
 theorem fastTaskResult_sound (Q : Prepared) (cut : Cut Q) (data : ByteArray)
    (M : Mx) (hM : M = ofCols Q.E) (P : Fast32.Pre M.m M.n)
    (hP : Fast32.TablesOK M Q.P P) (hmax : Q.P.maxTouch ≤ 32)
    (hm : M.m ≤ 192) (hn : M.n < 2 ^ 31) (hlog : cut.snap.logm < 2 ^ 64)
    (hcap : cut.snap.chosen.length ≤ M.n + 1)
    (hsy : ExecP6.syndOKAux cut.snap.synd M.m cut.snap.odd = true)
    (pos fuel : Nat)
    (hok : (Fast32.node P data
      (Fast32.leaf P Q.W (groupArrays Q.G) Q.out data) fuel cut.snap.chosen.length
      (Fast32.setPos pos.toUInt32 (Fast32.initState M Q.P cut.snap (M.n + 1)))).ok = true) :
    Good1 Q.E.toMat Q.W (permsOf Q.E.n Q.G) (listSet Q.E.n Q.out)
      (cutSel Q cut) (cutAvail Q cut) := by
  subst M
  have hN := prepared_wf Q
  obtain ⟨hr, hdis, hne⟩ := cut_rep Q cut
  have hperm : ∀ g ∈ Q.G, permOK Q.E.n g.g g.gi = true :=
    fun g hg => List.all_eq_true.mp Q.permutations g hg
  have hleaf := Fast32.leaf_sound Q.E Q.wf Q.P hN P hP hm
    Q.W Q.G Q.out data hperm
  have hi := Fast32.initState_inv Q.E Q.P P hN (cutSel Q cut) (cutAvail Q cut)
    cut.snap hr ((ofCols Q.E).n + 1) hmax hm hn hlog hcap hsy
  have hip := Fast32.setPos_inv Q.E Q.P P _ hi pos.toUInt32
  have hn32 : Q.E.n < 2 ^ 32 := by
    change Q.E.n < 2 ^ 31 at hn
    omega
  have hnode := Fast32.node_main Q.E Q.P P Q.W (permsOf Q.E.n Q.G)
    (listSet Q.E.n Q.out) data (Fast32.leaf P Q.W (gArr Q.G) Q.out data)
    Q.wf hN hP hm hn32 hleaf fuel cut.snap.chosen.length (cutSel Q cut) (cutAvail Q cut)
    _ _ hdis hne hip rfl hok
  exact hnode.2.2

 theorem checkTaskCountFast_sound (Q : Prepared) (cut : Cut Q) (data : ByteArray)
    (fuel count : Nat) (h : checkTaskCountFast Q cut data fuel = some count) :
    Good1 Q.E.toMat Q.W (permsOf Q.E.n Q.G) (listSet Q.E.n Q.out)
      (cutSel Q cut) (cutAvail Q cut) := by
  unfold checkTaskCountFast at h
  split at h
  swap
  · contradiction
  rename_i hsize
  split at h
  swap
  · contradiction
  rename_i hguard
  obtain ⟨hmax, hm, _, hn, hlog, hcap, hsy⟩ := hguard
  split at h
  · contradiction
  rename_i packed hpacked
  split at h
  · contradiction
  rename_i pos hstart
  dsimp only at h
  split at h
  swap
  · contradiction
  rename_i hok
  simp only [Bool.and_eq_true] at hok
  rw [Fast32.nodeDirect_eq _ _ _ _ _ hsize.2 hm] at hok
  exact fastTaskResult_sound Q cut data Q.M Q.matrix_eq packed.val packed.property
    hmax hm hn hlog hcap hsy pos fuel hok.1

/-- Both acceptance paths establish the same canonical Good1 statement. -/
 theorem checkTaskCount_sound (Q : Prepared) (cut : Cut Q) (data : ByteArray)
    (fuel count : Nat) (h : checkTaskCount Q cut data fuel = some count) :
    Good1 Q.E.toMat Q.W (permsOf Q.E.n Q.G) (listSet Q.E.n Q.out)
      (cutSel Q cut) (cutAvail Q cut) := by
  cases hf : checkTaskCountFast Q cut data fuel with
  | none =>
    simp only [checkTaskCount, hf] at h
    exact checkTaskCountNat_sound Q cut data fuel count h
  | some fastCount =>
    exact checkTaskCountFast_sound Q cut data fuel fastCount hf

 theorem checkTask_sound (Q : Prepared) (cut : Cut Q) (data : ByteArray)
    (fuel : Nat) (h : checkTask Q cut data fuel = true) :
    Good1 Q.E.toMat Q.W (permsOf Q.E.n Q.G) (listSet Q.E.n Q.out)
      (cutSel Q cut) (cutAvail Q cut) := by
  unfold checkTask at h
  cases hc : checkTaskCount Q cut data fuel with
  | none => simp [hc] at h
  | some count => exact checkTaskCount_sound Q cut data fuel count hc

#print axioms cut_rep
#print axioms checkTaskCountNat_sound
#print axioms checkTaskCountFast_sound
#print axioms checkTaskCount_sound
#print axioms checkTask_sound
end CDCert.V3.Native
