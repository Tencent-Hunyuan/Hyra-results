/- Instance of the frozen D template `ChunkCheckerSound` (S6) for the executable checker. -/
import CDCert.CheckSound

open Matrix

namespace CDCert

/-- Column lists of a matrix. -/
def ofMat (M : Mat) : Cols :=
  ⟨M.m, M.k, M.n,
   Array.ofFn (fun c : Fin M.n => ((List.finRange M.m).filter (fun d => decide (M.H d c ≠ 0))).map Fin.val),
   Array.ofFn (fun c : Fin M.n => ((List.finRange M.k).filter (fun j => decide (M.L j c ≠ 0))).map Fin.val)⟩

lemma getD_ofFn_list {n a : ℕ} (f : Fin n → List (Fin a)) (c : ℕ) (hc : c < n) :
    (Array.ofFn (fun c => (f c).map Fin.val)).getD c [] = (f ⟨c, hc⟩).map Fin.val := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hc]; rfl

lemma ofMat_wf (M : Mat) : (ofMat M).WF := by
  refine ⟨Array.size_ofFn, Array.size_ofFn, fun c hc => ?_, fun c hc => ?_⟩
  · have hc' : c < M.n := hc
    show (List.Nodup _) ∧ _
    erw [getD_ofFn_list _ c hc']
    refine ⟨((List.nodup_finRange _).filter _).map Fin.val_injective, fun d hd => ?_⟩
    obtain ⟨d', -, rfl⟩ := List.mem_map.mp hd
    exact d'.2
  · have hc' : c < M.n := hc
    show (List.Nodup _) ∧ _
    erw [getD_ofFn_list _ c hc']
    refine ⟨((List.nodup_finRange _).filter _).map Fin.val_injective, fun d hd => ?_⟩
    obtain ⟨d', -, rfl⟩ := List.mem_map.mp hd
    exact d'.2

lemma mem_ofMat_list {a n : ℕ} (A : Matrix (Fin a) (Fin n) (ZMod 2)) (d : Fin a) (c : Fin n) :
    (if d.val ∈ (Array.ofFn (fun c : Fin n => ((List.finRange a).filter (fun d => decide (A d c ≠ 0))).map Fin.val)).getD c.val []
      then (1 : ZMod 2) else 0) = A d c := by
  rw [getD_ofFn_list _ c.val c.2]
  have : (d.val ∈ ((List.finRange a).filter (fun d' => decide (A d' ⟨c.val, c.2⟩ ≠ 0))).map Fin.val) ↔ A d c ≠ 0 := by
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Fin.val_inj,
      exists_eq_right]
  by_cases h : A d c = 0
  · rw [if_neg (fun hm => (this.1 hm) h), h]
  · rw [if_pos (this.2 h), zmod2_ne_zero h]

/-- The executable checker as a function of a `Mat` (the shape of the frozen template). -/
def chk (cl : Bool) (M : Mat) (W : ℕ) (key : Fin M.n → ℕ) (r : Fin M.n) (bytes : ByteArray) : Bool :=
  (checkChunk (ofMat M) (ofMat M).touch cl W bytes (Array.ofFn key) r 0).isSome

theorem chk_sound (cl : Bool) : ChunkCheckerSound cl (chk cl) := by
  intro M W key r bytes h
  obtain ⟨m, k, n, H, L⟩ := M
  unfold chk at h
  obtain ⟨⟨t, p⟩, hs⟩ := Option.isSome_iff_exists.mp h
  have := Cols.checkChunk_sound (ofMat ⟨m, k, n, H, L⟩) cl W bytes (ofMat_wf _) (Array.ofFn key) r 0 t p hs
  have hkey : (fun c : Fin n => (Array.ofFn key).getD c.val 0) = key := by
    funext c; rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos c.2]; rfl
  have key2 : ∀ (H' : Matrix (Fin m) (Fin n) (ZMod 2)) (L' : Matrix (Fin k) (Fin n) (ZMod 2)),
      H' = H → L' = L → Mat.chunkOK ⟨m, k, n, H', L'⟩ cl W key r t.toTrace →
      Mat.chunkOK ⟨m, k, n, H, L⟩ cl W key r t.toTrace := by
    rintro H' L' rfl rfl h; exact h
  refine ⟨t.toTrace, key2 _ _ (funext fun d => funext fun c => mem_ofMat_list H d c)
    (funext fun j => funext fun c => mem_ofMat_list L j c) ?_⟩
  rw [← hkey]
  exact this

end CDCert
