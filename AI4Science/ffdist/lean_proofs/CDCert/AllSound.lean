/- Soundness of the whole-certificate checker `checkAll` (CDCert/CoreAll.lean). -/
import CDCert.CoreAll
import CDCert.CheckSound
import CDCert.Transfer

open Matrix

namespace CDCert

/-! ### Permutations from arrays -/

lemma permOK_spec {n : ℕ} {f fi : Array ℕ} (h : permOK n f fi = true) :
    (∀ c < n, f.getD c 0 < n ∧ fi.getD (f.getD c 0) 0 = c) ∧
    (∀ c < n, fi.getD c 0 < n ∧ f.getD (fi.getD c 0) 0 = c) := by
  unfold permOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨fun c hc => h.1 c hc, fun c hc => h.2 c hc⟩

/-- The permutation of `Fin n` given by checked arrays. -/
def toPerm {n : ℕ} (f fi : Array ℕ) (h : permOK n f fi = true) : Equiv.Perm (Fin n) where
  toFun c := ⟨f.getD c.val 0, ((permOK_spec h).1 c.val c.2).1⟩
  invFun c := ⟨fi.getD c.val 0, ((permOK_spec h).2 c.val c.2).1⟩
  left_inv c := by ext; exact ((permOK_spec h).1 c.val c.2).2
  right_inv c := by ext; exact ((permOK_spec h).2 c.val c.2).2

@[simp] lemma toPerm_val {n : ℕ} {f fi : Array ℕ} (h : permOK n f fi = true) (c : Fin n) :
    (toPerm f fi h c).val = f.getD c.val 0 := rfl

/-! ### ZMod 2 counting -/

lemma natCast_zmod2 (a : ℕ) : (a : ZMod 2) = if a % 2 = 1 then 1 else 0 := by
  rw [← ZMod.natCast_mod a 2]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

/-- Sum over `Fin k` of the indicator of a duplicate-free in-range list, restricted by a predicate. -/
lemma sum_list_indicator {k : ℕ} (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < k) (P : ℕ → Prop)
    [DecidablePred P] :
    (∑ x : Fin k, (if x.val ∈ l then (1 : ZMod 2) else 0) * (if P x.val then 1 else 0)) =
      ((l.filter (fun x => decide (P x))).length : ZMod 2) := by
  have : (∑ x : Fin k, (if x.val ∈ l then (1 : ZMod 2) else 0) * (if P x.val then 1 else 0)) =
      ∑ x : Fin k, (if x.val ∈ l ∧ P x.val then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl; intro x _
    by_cases h1 : x.val ∈ l <;> by_cases h2 : P x.val <;> simp [h1, h2]
  rw [this, Finset.sum_boole]
  congr 1
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [hx.1, hx.2]
  · intro a _ b _ h; exact Fin.ext h
  · intro y hy
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
    exact ⟨⟨y, hlt y hy.1⟩, by simp [hy.1, hy.2], rfl⟩

/-! ### Consequences of `symOK` -/

namespace Cols
variable (C : Cols)

def Amat (w : SymW) : Matrix (Fin C.toMat.k) (Fin C.toMat.k) (ZMod 2) := fun j j' => if j'.val ∈ w.A.getD j.val [] then 1 else 0
def Nmat (w : SymW) : Matrix (Fin C.toMat.k) (Fin C.toMat.m) (ZMod 2) := fun j d => if d.val ∈ w.N.getD j.val [] then 1 else 0

lemma symOK_parts {cl : Bool} {keys : Array ℕ} {w : SymW} (h : symOK C cl keys w = true) :
    permOK C.n w.g w.gi = true ∧ permOK C.m w.p w.pinv = true ∧
    (∀ c < C.n, (∀ d ∈ C.supp.getD c [], w.p.getD d 0 ∈ C.supp.getD (w.g.getD c 0) []) ∧
      (∀ e ∈ C.supp.getD (w.g.getD c 0) [], w.pinv.getD e 0 ∈ C.supp.getD c []) ∧
      keys.getD (w.g.getD c 0) 0 = keys.getD c 0) ∧
    (cl = false → rowsOK C.k C.k w.A = true ∧ rowsOK C.k C.m w.N = true ∧
      ∀ c < C.n, ∀ j < C.k, ((C.lab.getD c []).contains j ==
        xor (parity (w.A.getD j []) (C.lab.getD (w.g.getD c 0) []))
          (parity (w.N.getD j []) (C.supp.getD (w.g.getD c 0) []))) = true) := by
  unfold symOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hg, hp⟩, hc⟩, hl⟩ := h
  refine ⟨hg, hp, fun c hc' => ?_, fun hcl => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hc c hc'
    exact ⟨h1, h2, by simpa using h3⟩
  · rcases hl with hl | hl
    · simp [hcl] at hl
    · obtain ⟨⟨hA, hN⟩, hL⟩ := hl
      exact ⟨hA, hN, fun c hc' j hj => hL c hc' j hj⟩

lemma symOK_H {cl : Bool} {keys : Array ℕ} {w : SymW} (h : symOK C cl keys w = true)
    (d : Fin C.m) (c : Fin C.n) :
    C.toMat.H (toPerm w.p w.pinv (C.symOK_parts h).2.1 d) (toPerm w.g w.gi (C.symOK_parts h).1 c) =
      C.toMat.H d c := by
  obtain ⟨hg, hp, hc, _⟩ := C.symOK_parts h
  obtain ⟨h1, h2, _⟩ := hc c.val c.2
  show (if (w.p.getD d.val 0) ∈ C.supp.getD (w.g.getD c.val 0) [] then (1 : ZMod 2) else 0) =
    (if d.val ∈ C.supp.getD c.val [] then 1 else 0)
  by_cases hd : d.val ∈ C.supp.getD c.val []
  · rw [if_pos (h1 _ hd), if_pos hd]
  · rw [if_neg hd, if_neg]
    intro hm
    have := h2 _ hm
    rw [((permOK_spec hp).1 d.val d.2).2] at this
    exact hd this

lemma symOK_key {cl : Bool} {keys : Array ℕ} {w : SymW} (h : symOK C cl keys w = true) (c : Fin C.n) :
    keys.getD (toPerm w.g w.gi (C.symOK_parts h).1 c).val 0 = keys.getD c.val 0 :=
  ((C.symOK_parts h).2.2.1 c.val c.2).2.2

lemma rowsOK_spec {rows bound : ℕ} {a : Array (List ℕ)} (h : rowsOK rows bound a = true) :
    ∀ j < rows, (a.getD j []).Nodup ∧ ∀ x ∈ a.getD j [], x < bound := by
  unfold rowsOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  intro j hj
  exact ⟨(h.2 j hj).1, fun x hx => (h.2 j hj).2 x hx⟩

lemma parity_eq (l s : List ℕ) :
    (if parity l s = true then (1 : ZMod 2) else 0) = ((l.filter (fun x => decide (x ∈ s))).length : ZMod 2) := by
  rw [natCast_zmod2]
  unfold parity
  have : l.filter (fun x => s.contains x) = l.filter (fun x => decide (x ∈ s)) := by
    apply List.filter_congr; intro x _; simp
  rw [this]
  by_cases h : (l.filter (fun x => decide (x ∈ s))).length % 2 = 1 <;> simp [h]

lemma symOK_L {keys : Array ℕ} {w : SymW} (h : symOK C false keys w = true) (j : Fin C.k) (c : Fin C.n) :
    C.toMat.L j c = (C.Amat w * C.toMat.L + C.Nmat w * C.toMat.H) j (toPerm w.g w.gi (C.symOK_parts h).1 c) := by
  obtain ⟨hA, hN, hL⟩ := (C.symOK_parts h).2.2.2 rfl
  have hj := hL c.val c.2 j.val j.2
  set gc := (toPerm w.g w.gi (C.symOK_parts h).1 c)
  have hgc : gc.val = w.g.getD c.val 0 := rfl
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  have e1 : (∑ x : Fin C.k, C.Amat w j x * C.toMat.L x gc) =
      (((w.A.getD j.val []).filter (fun x => decide (x ∈ C.lab.getD (w.g.getD c.val 0) []))).length : ZMod 2) := by
    rw [← sum_list_indicator _ (rowsOK_spec hA j.val j.2).1 (rowsOK_spec hA j.val j.2).2]
    apply Finset.sum_congr rfl; intro x _; rw [← hgc]; rfl
  have e2 : (∑ x : Fin C.m, C.Nmat w j x * C.toMat.H x gc) =
      (((w.N.getD j.val []).filter (fun x => decide (x ∈ C.supp.getD (w.g.getD c.val 0) []))).length : ZMod 2) := by
    rw [← sum_list_indicator _ (rowsOK_spec hN j.val j.2).1 (rowsOK_spec hN j.val j.2).2]
    apply Finset.sum_congr rfl; intro x _; rw [← hgc]; rfl
  erw [e1, e2, ← parity_eq, ← parity_eq]
  show (if j.val ∈ C.lab.getD c.val [] then (1 : ZMod 2) else 0) = _
  have hc : (C.lab.getD c.val []).contains j.val = decide (j.val ∈ C.lab.getD c.val []) := by simp
  rw [hc] at hj
  have key : ∀ (P : Prop) [Decidable P] (a b : Bool), (decide P == xor a b) = true →
      (if P then (1 : ZMod 2) else 0) = (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
    intro P _ a b h
    by_cases hP : P <;> cases a <;> cases b <;> simp_all <;> decide
  exact key _ _ _ hj

end Cols


/-! ### The whole-certificate theorem -/

lemma chunkFull_some {C : Cols} {touch : Array (List (Fin C.n))} {cl : Bool} {W : ℕ} {keys : Array ℕ} {nr : ℕ}
    {token : List ℕ} {position : ℕ} {r : Fin C.n} {data : ByteArray}
    (h : chunkFull C touch cl W keys nr token position r data = true) :
    ∃ t q, checkChunk C touch cl W data keys r 63 = some (t, q) := by
  unfold chunkFull at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  · exact absurd h (by simp)
  · rename_i t q hq; exact ⟨t, q, hq⟩

structure AllParts (C : Cols) (cl : Bool) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (token : List ℕ)
    (chunks : Array ByteArray) : Prop where
  wf : C.WF
  sym : ∀ w ∈ G, symOK C cl keys w = true
  cover : ∀ c < C.n, ∃ w ∈ G, (Array.ofFn (fun c : Fin C.n => roots.contains c.val)).getD (w.g.getD c 0) false = true
  chunk : ∀ i < roots.size, ∃ h : roots.getD i 0 < C.n,
    chunkFull C C.touch cl W keys roots.size token i ⟨roots.getD i 0, h⟩ (chunks.getD i ByteArray.empty) = true

lemma checkAll_parts {C : Cols} {cl : Bool} {W : ℕ} {keys roots : Array ℕ} {G : List SymW} {token : List ℕ}
    {chunks : Array ByteArray} (h : checkAll C cl W keys roots G token chunks = true) :
    AllParts C cl W keys roots G token chunks := by
  unfold checkAll at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hwf, hG⟩, hcov⟩, _⟩, hch⟩ := h
  refine ⟨of_decide_eq_true hwf, fun w hw => List.all_eq_true.mp hG w hw, fun c hc => ?_, fun i hi => ?_⟩
  · have := List.all_eq_true.mp hcov c (List.mem_range.mpr hc)
    exact List.any_eq_true.mp this
  · have := List.all_eq_true.mp hch i (List.mem_range.mpr hi)
    by_cases hr : roots.getD i 0 < C.n
    · rw [dif_pos hr] at this; exact ⟨hr, this⟩
    · rw [dif_neg hr] at this; exact absurd this (by simp)

/-- Roots as columns. -/
def rootsF (C : Cols) (roots : Array ℕ) : List (Fin C.n) := (List.finRange C.n).filter (fun c => roots.contains c.val)

lemma chunks_ok {C : Cols} {cl : Bool} {W : ℕ} {keys roots : Array ℕ} {G : List SymW} {token : List ℕ}
    {chunks : Array ByteArray} (hp : AllParts C cl W keys roots G token chunks) :
    ∀ r ∈ rootsF C roots, ∃ t : Trace, C.toMat.chunkOK cl W (fun c => keys.getD c.val 0) r t := by
  intro r hr
  simp only [rootsF, List.mem_filter, List.mem_finRange, true_and, Array.contains_iff_mem] at hr
  obtain ⟨i, hi, hri⟩ := Array.mem_iff_getElem.mp hr
  obtain ⟨hlt, hfull⟩ := hp.chunk i hi
  obtain ⟨t, q, hq⟩ := chunkFull_some hfull
  have hrr : (⟨roots.getD i 0, hlt⟩ : Fin C.n) = r := by
    ext; simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, hri]
  rw [hrr] at hq
  exact ⟨t.toTrace, Cols.checkChunk_sound C cl W _ hp.wf keys r 63 t q hq⟩

lemma cover_ok {C : Cols} {cl : Bool} {W : ℕ} {keys roots : Array ℕ} {G : List SymW} {token : List ℕ}
    {chunks : Array ByteArray} (hp : AllParts C cl W keys roots G token chunks) (c : Fin C.n) :
    ∃ w, ∃ hw : w ∈ G, toPerm w.g w.gi (C.symOK_parts (hp.sym w hw)).1 c ∈ rootsF C roots := by
  obtain ⟨w, hw, hr⟩ := hp.cover c.val c.2
  refine ⟨w, hw, ?_⟩
  have hlt := ((permOK_spec (C.symOK_parts (hp.sym w hw)).1).1 c.val c.2).1
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hlt] at hr
  simp only [Option.getD_some] at hr
  simp only [rootsF, List.mem_filter, List.mem_finRange, true_and]
  exact hr

/-- **Whole-certificate soundness (circuit).** If `checkAll` accepts the matrix, the key/root lists, the
symmetry witnesses and one record stream per root, then `d(H,L) > W` for the matrix the file denotes. -/
theorem checkAll_sound (C : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (token : List ℕ)
    (chunks : Array ByteArray) (h : checkAll C false W keys roots G token chunks = true) :
    C.toMat.DistGt W := by
  have hp := checkAll_parts h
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
    obtain ⟨w, hw, hr⟩ := cover_ok hp c
    exact ⟨_, List.mem_map.mpr ⟨⟨w, hw⟩, List.mem_attach _ _, rfl⟩, hr⟩
  · exact chunks_ok hp

/-- **Whole-certificate soundness (classical CDLC1).** -/
theorem checkAll_soundCl (C : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (token : List ℕ)
    (chunks : Array ByteArray) (h : checkAll C true W keys roots G token chunks = true) :
    C.toMat.CodeDistGt W := by
  have hp := checkAll_parts h
  let G' : List (Equiv.Perm (Fin C.n)) :=
    G.attach.map (fun w => toPerm (n := C.n) w.1.g w.1.gi (C.symOK_parts (hp.sym w.1 w.2)).1)
  apply stmt_orbitCoverCl C.toMat W (fun c => keys.getD c.val 0) (rootsF C roots) G'
  · intro g hg
    obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hg
    exact stmt_symWitnessCl C.toMat _ (toPerm w.p w.pinv (C.symOK_parts (hp.sym w hw)).2.1)
      (C.symOK_H (hp.sym w hw))
  · intro g hg c
    obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hg
    exact C.symOK_key (hp.sym w hw) c
  · intro c
    obtain ⟨w, hw, hr⟩ := cover_ok hp c
    exact ⟨_, List.mem_map.mpr ⟨⟨w, hw⟩, List.mem_attach _ _, rfl⟩, hr⟩
  · exact chunks_ok hp

end CDCert
