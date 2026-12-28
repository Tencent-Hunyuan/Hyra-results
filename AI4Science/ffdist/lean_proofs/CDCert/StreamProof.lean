/- Proofs of the streaming statements S9, S9′, S10 (StreamSpec.lean). -/
import CDCert.StreamSpec
import CDCert.FastMain
import CDCert.TransferSound

open Matrix

namespace CDCert
namespace Fast

structure PlanParts (C : Cols) (cl : Bool) (keys roots : Array ℕ) (G : List SymW) : Prop where
  wf : C.WF
  inr : ∀ r ∈ roots, r < C.n
  sym : ∀ w ∈ G, symOK C cl keys w = true
  cover : ∀ c < C.n, ∃ w ∈ G, (Array.ofFn (fun c : Fin C.n => roots.contains c.val)).getD (w.g.getD c 0) false = true

lemma checkPlan_parts {C : Cols} {cl : Bool} {keys roots : Array ℕ} {G : List SymW}
    (h : checkPlan C cl keys roots G = true) : PlanParts C cl keys roots G := by
  unfold checkPlan at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hwf, hr⟩, hG⟩, hcov⟩ := h
  refine ⟨of_decide_eq_true hwf, fun r hr' => ?_, fun w hw => List.all_eq_true.mp hG w hw, fun c hc => ?_⟩
  · rw [Array.all_eq_true_iff_forall_mem] at hr; simpa using hr r hr'
  · exact List.any_eq_true.mp (List.all_eq_true.mp hcov c (List.mem_range.mpr hc))

lemma fastChunkFull_some {M : Mx} {cl : Bool} {W : ℕ} {keys : Array ℕ} {nr : ℕ} {token : List ℕ} {position r : ℕ}
    {data : ByteArray} (h : fastChunkFull M cl W keys nr token position r data = true) :
    ∃ st, chunk M cl W data keys r = some st := by
  unfold fastChunkFull at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  · exact absurd h (by simp)
  · rename_i st hst; exact ⟨st, hst⟩

lemma stream_chunks {C : Cols} {cl : Bool} {W : ℕ} {keys roots : Array ℕ} {token : List ℕ} {chunk : ℕ → ByteArray}
    (hwf : C.WF) (hall : ∀ i < roots.size, fastChunkFull (ofCols C) cl W keys roots.size token i (roots.getD i 0) (chunk i) = true) :
    ∀ r ∈ rootsF C roots, ∃ t : Trace, C.toMat.chunkOK cl W (fun c => keys.getD c.val 0) r t := by
  intro r hr
  simp only [rootsF, List.mem_filter, List.mem_finRange, true_and, Array.contains_iff_mem] at hr
  obtain ⟨i, hi, hri⟩ := Array.mem_iff_getElem.mp hr
  have hget : roots.getD i 0 = r.val := by simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, hri]
  obtain ⟨st, hst⟩ := fastChunkFull_some (hall i hi)
  rw [hget] at hst
  exact stmt_chunkSound C cl W (chunk i) keys r st hwf hst

lemma stream_cover {C : Cols} {cl : Bool} {keys roots : Array ℕ} {G : List SymW} (hp : PlanParts C cl keys roots G)
    (c : Fin C.n) : ∃ w, ∃ hw : w ∈ G, toPerm w.g w.gi (C.symOK_parts (hp.sym w hw)).1 c ∈ rootsF C roots := by
  obtain ⟨w, hw, hr⟩ := hp.cover c.val c.2
  refine ⟨w, hw, ?_⟩
  have hlt := ((permOK_spec (C.symOK_parts (hp.sym w hw)).1).1 c.val c.2).1
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hlt] at hr
  simp only [Option.getD_some] at hr
  simp only [rootsF, List.mem_filter, List.mem_finRange, true_and]
  exact hr

theorem stmt_streamSound : Stmt_streamSound := by
  intro C W keys roots G token chunk hplan hall
  have hp := checkPlan_parts hplan
  let G' : List (Equiv.Perm (Fin C.n)) :=
    G.attach.map (fun w => toPerm (n := C.n) w.1.g w.1.gi (C.symOK_parts (hp.sym w.1 w.2)).1)
  apply stmt_orbitCover C.toMat W (fun c => keys.getD c.val 0) (rootsF C roots) G'
  · intro g hg
    obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hg
    exact stmt_symWitness C.toMat _ (toPerm w.p w.pinv (C.symOK_parts (hp.sym w hw)).2.1)
      (C.Amat w) (C.Nmat w) (C.symOK_H (hp.sym w hw)) (C.symOK_L (hp.sym w hw))
  · intro g hg c
    obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hg
    exact C.symOK_key (hp.sym w hw) c
  · intro c
    obtain ⟨w, hw, hr⟩ := stream_cover hp c
    exact ⟨_, List.mem_map.mpr ⟨⟨w, hw⟩, List.mem_attach _ _, rfl⟩, hr⟩
  · exact stream_chunks hp.wf hall

theorem stmt_streamSoundCl : Stmt_streamSoundCl := by
  intro C W keys roots G token chunk hplan hall
  have hp := checkPlan_parts hplan
  let G' : List (Equiv.Perm (Fin C.n)) :=
    G.attach.map (fun w => toPerm (n := C.n) w.1.g w.1.gi (C.symOK_parts (hp.sym w.1 w.2)).1)
  apply stmt_orbitCoverCl C.toMat W (fun c => keys.getD c.val 0) (rootsF C roots) G'
  · intro g hg
    obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hg
    exact stmt_symWitnessCl C.toMat _ (toPerm w.p w.pinv (C.symOK_parts (hp.sym w hw)).2.1) (C.symOK_H (hp.sym w hw))
  · intro g hg c
    obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hg
    exact C.symOK_key (hp.sym w hw) c
  · intro c
    obtain ⟨w, hw, hr⟩ := stream_cover hp c
    exact ⟨_, List.mem_map.mpr ⟨⟨w, hw⟩, List.mem_attach _ _, rfl⟩, hr⟩
  · exact stream_chunks hp.wf hall

theorem stmt_streamFullSound : Stmt_streamFullSound := by
  intro F C kappa P A N W keys roots G token chunk ht hplan hall
  exact transferOK_sound F C kappa P A N W ht (stmt_streamSound C W keys roots G token chunk hplan hall)

end Fast
end CDCert
