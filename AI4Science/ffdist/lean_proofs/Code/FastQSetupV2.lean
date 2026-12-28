/-
Code/FastQSetupV2.lean — Fast symmetry/group setup check (`symOKF`, `groupOKF`, `groupQOKF`) and
machine-checked equivalence to the frozen `CDCert.symOK`, `TwoLevel.Exec.groupOK`, `Code.Exec.groupQOK`.
Pure total safe Lean, 0 sorry, standard axioms only.
-/
import Code.ExecQ
import Mathlib.Tactic

namespace CDCert.Code.ExecQSetupV2
open CDCert CDCert.TwoLevel.Exec CDCert.Code.Exec

/-! ## Executable fast setup (pure structural recursion, 0 Id.run / ForIn / let mut) -/

def parityArr (row : ByteArray) : List Nat → Bool → Bool
  | [], acc => acc
  | x :: xs, acc => parityArr row xs (if row.get! x == 1 then !acc else acc)

def fillFlagRow (bound : Nat) : List Nat → ByteArray → ByteArray
  | [], b => b
  | x :: xs, b => fillFlagRow bound xs (if x < bound then b.set! x 1 else b)

def mkFlagRow (bound : Nat) (xs : List Nat) : ByteArray :=
  fillFlagRow bound xs (ByteArray.mk (Array.replicate bound 0))

def symOKF (C : Cols) (cl : Bool) (keys : Array Nat)
    (suppRows labRows : Array ByteArray) (w : SymW) : Bool :=
  permOK C.n w.g w.gi && permOK C.m w.p w.pinv &&
  (List.range C.n).all (fun c =>
    let gc := w.g.getD c 0
    let sgc := suppRows.getD gc ByteArray.empty
    let sc := suppRows.getD c ByteArray.empty
    (C.supp.getD c []).all (fun d => sgc.get! (w.p.getD d 0) == 1) &&
    (C.supp.getD gc []).all (fun e => sc.get! (w.pinv.getD e 0) == 1) &&
    keys.getD gc 0 == keys.getD c 0) &&
  (cl || (rowsOK C.k C.k w.A && rowsOK C.k C.m w.N &&
    (List.range C.n).all (fun c =>
      let gc := w.g.getD c 0
      let lc := labRows.getD c ByteArray.empty
      let lgc := labRows.getD gc ByteArray.empty
      let sgc := suppRows.getD gc ByteArray.empty
      (List.range C.k).all (fun j =>
        (lc.get! j == 1) ==
          xor (parityArr lgc (w.A.getD j []) false) (parityArr sgc (w.N.getD j []) false)))))

def groupOKF (E : Cols) (keys roots : Array Nat) (G : List SymW) : Bool :=
  let suppRows := Array.ofFn (fun c : Fin E.n => mkFlagRow E.m (E.supp.getD c.val []))
  let labRows := Array.ofFn (fun c : Fin E.n => mkFlagRow E.k (E.lab.getD c.val []))
  G.all (symOKF E false keys suppRows labRows) &&
  G.any (fun w => (List.range E.n).all (fun c => w.g.getD c 0 == c)) &&
  G.all (fun a => G.all (fun b =>
    let comp := ((List.range E.n).map (fun c => a.g.getD (b.g.getD c 0) 0)).toArray
    G.any (fun w => w.g.extract 0 E.n == comp))) &&
  roots.all (· < E.n) &&
  (List.range E.n).all (fun c => G.any (fun w => roots.contains (w.g.getD c 0)))

def groupQOKF (E : Cols) (keys roots : Array Nat) (G : List SymW) (grp : Array Nat) (mem : Array (List Nat)) : Bool :=
  groupOKF E keys roots G && memOK E.n grp mem &&
  G.all (fun w => (List.range E.n).all (fun c =>
    let gc := grp.getD (w.g.getD c 0) 0
    (mem.getD (grp.getD c 0) []).all (fun c' => grp.getD (w.g.getD c' 0) 0 == gc) &&
    (mem.getD (grp.getD c 0) []).length == (mem.getD gc []).length))

/-! ## Soundness / exact equivalence proofs -/

private lemma byteArray_get!_eq (b : ByteArray) (i : Nat) (hi : i < b.size) :
    b.get! i = b.data[i]'hi := by
  show b.data[i]! = b.data[i]'hi
  exact getElem!_pos b.data i hi

private lemma byteArray_get!_oob (b : ByteArray) (i : Nat) (hi : ¬ i < b.size) :
    b.get! i = 0 := by
  show b.data[i]! = 0
  exact getElem!_neg b.data i hi

private lemma byteArray_set!_size (b : ByteArray) (i : Nat) (v : UInt8) :
    (b.set! i v).size = b.size := by
  change (b.data.set! i v).size = b.data.size
  simp

private lemma byteArray_set!_get! (b : ByteArray) (i j : Nat) (v : UInt8)
    (hi : i < b.size) (hj : j < b.size) :
    (b.set! i v).get! j = if i = j then v else b.get! j := by
  have hj'' : j < (b.set! i v).size := by rw [byteArray_set!_size]; exact hj
  rw [byteArray_get!_eq _ _ hj'', byteArray_get!_eq _ _ hj]
  change (b.data.set! i v)[j]'(by simpa using hj) = if i = j then v else b.data[j]'hj
  have hi' : i < b.data.size := hi
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi', ↓reduceDIte, Array.getElem_set]
  rfl

lemma fillFlagRow_size (bound : Nat) (xs : List Nat) (b : ByteArray) :
    (fillFlagRow bound xs b).size = b.size := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [fillFlagRow]
    rw [ih]
    split_ifs
    · exact byteArray_set!_size b x 1
    · rfl

lemma fillFlagRow_get! (bound : Nat) (xs : List Nat) (b : ByteArray) (hb : b.size = bound)
    (i : Nat) (hi : i < bound) :
    ((fillFlagRow bound xs b).get! i == 1) = (xs.contains i || (b.get! i == 1)) := by
  induction xs generalizing b with
  | nil => simp [fillFlagRow]
  | cons x xs ih =>
    simp only [fillFlagRow, List.contains_cons]
    have hb' : (if x < bound then b.set! x 1 else b).size = bound := by
      split_ifs
      · rw [byteArray_set!_size, hb]
      · exact hb
    rw [ih _ hb']
    by_cases hxb : x < bound
    · rw [if_pos hxb, byteArray_set!_get! b x i 1 (by omega) (by omega)]
      by_cases hxi : x = i
      · subst hxi; simp
      · have hne : (i == x) = false := beq_false_of_ne (Ne.symm hxi)
        simp [hxi, hne]
    · rw [if_neg hxb]
      have hne : (i == x) = false := beq_false_of_ne (by omega)
      simp [hne]

lemma mkFlagRow_get! (bound : Nat) (xs : List Nat) (i : Nat) (hi : i < bound) :
    ((mkFlagRow bound xs).get! i == 1) = xs.contains i := by
  unfold mkFlagRow
  have hb : (ByteArray.mk (Array.replicate bound 0)).size = bound := by
    simp [ByteArray.size]
  rw [fillFlagRow_get! bound xs _ hb i hi]
  have hz : (ByteArray.mk (Array.replicate bound 0)).get! i = 0 := by
    rw [byteArray_get!_eq _ _ (by omega)]
    simp
  rw [hz]
  simp

lemma parityArr_eq (row : ByteArray) (s : List Nat) (l : List Nat) (acc : Bool)
    (h : ∀ x ∈ l, (row.get! x == 1) = s.contains x) :
    parityArr row l acc = xor acc (CDCert.parity l s) := by
  induction l generalizing acc with
  | nil => simp [parityArr, CDCert.parity]
  | cons x xs ih =>
    simp only [parityArr]
    have hx : (row.get! x == 1) = s.contains x := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, (row.get! y == 1) = s.contains y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [ih _ hxs, hx]
    unfold CDCert.parity
    cases hs : s.contains x
    · simp only [List.filter_cons, hs, Bool.false_eq_true, ↓reduceIte]
    · simp only [List.filter_cons, hs, ↓reduceIte, List.length_cons]
      have hmod : (((xs.filter (fun y => s.contains y)).length + 1) % 2 == 1) =
                  !((xs.filter (fun y => s.contains y)).length % 2 == 1) := by
        set k := (xs.filter (fun y => s.contains y)).length
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
        · have h1' : (k + 1) % 2 = 1 := by omega
          rw [h0, h1']; rfl
        · have h0' : (k + 1) % 2 = 0 := by omega
          rw [h1, h0']; rfl
      rw [hmod]
      cases acc <;> cases ((xs.filter (fun y => s.contains y)).length % 2 == 1) <;> rfl

private lemma permOK_lt {n : Nat} {f fi : Array Nat} (h : permOK n f fi = true)
    {c : Nat} (hc : c < n) : f.getD c 0 < n := by
  unfold permOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact (h.1 c hc).1

private lemma permOK_inv_lt {n : Nat} {f fi : Array Nat} (h : permOK n f fi = true)
    {c : Nat} (hc : c < n) : fi.getD c 0 < n := by
  unfold permOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact (h.2 c hc).1

private lemma rowsOK_mem_lt {rows bound : Nat} {a : Array (List Nat)} (h : rowsOK rows bound a = true)
    {j : Nat} (hj : j < rows) {x : Nat} (hx : x ∈ a.getD j []) : x < bound := by
  unfold rowsOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact (h.2 j hj).2 x hx

lemma mkFlagRow_get!_true (bound : Nat) (xs : List Nat) (i : Nat)
    (h : ((mkFlagRow bound xs).get! i == 1) = true) : xs.contains i = true := by
  by_cases hi : i < bound
  · rwa [mkFlagRow_get! bound xs i hi] at h
  · have hsz : (mkFlagRow bound xs).size = bound := by
      unfold mkFlagRow; rw [fillFlagRow_size]; simp [ByteArray.size]
    have h0 : (mkFlagRow bound xs).get! i = 0 :=
      byteArray_get!_oob _ _ (by omega)
    rw [h0] at h
    exact absurd h (by decide)

lemma symOKF_sound (C : Cols) (cl : Bool) (keys : Array Nat) (w : SymW)
    (h : symOKF C cl keys
      (Array.ofFn (fun c : Fin C.n => mkFlagRow C.m (C.supp.getD c.val [])))
      (Array.ofFn (fun c : Fin C.n => mkFlagRow C.k (C.lab.getD c.val []))) w = true) :
    CDCert.symOK C cl keys w = true := by
  set suppRows := Array.ofFn (fun c : Fin C.n => mkFlagRow C.m (C.supp.getD c.val []))
  set labRows := Array.ofFn (fun c : Fin C.n => mkFlagRow C.k (C.lab.getD c.val []))
  unfold symOKF at h
  unfold CDCert.symOK
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨hp1, hp2⟩, hpart1⟩, hpart2⟩
  have hsuppRow : ∀ c, c < C.n → suppRows.getD c ByteArray.empty = mkFlagRow C.m (C.supp.getD c []) := by
    intro c hc; simp [suppRows, Array.getD, hc]
  have hlabRow : ∀ c, c < C.n → labRows.getD c ByteArray.empty = mkFlagRow C.k (C.lab.getD c []) := by
    intro c hc; simp [labRows, Array.getD, hc]
  refine ⟨⟨⟨hp1, hp2⟩, ?_⟩, ?_⟩
  · rw [List.all_eq_true] at hpart1 ⊢
    intro c hc
    have hcn : c < C.n := List.mem_range.mp hc
    have hgc : w.g.getD c 0 < C.n := permOK_lt hp1 hcn
    have hc' := hpart1 c hc
    simp only [hsuppRow c hcn, hsuppRow (w.g.getD c 0) hgc, Bool.and_eq_true, List.all_eq_true] at hc' ⊢
    exact ⟨⟨fun d hd => mkFlagRow_get!_true _ _ _ (hc'.1.1 d hd),
            fun e he => mkFlagRow_get!_true _ _ _ (hc'.1.2 e he)⟩, hc'.2⟩
  · rw [Bool.or_eq_true] at hpart2 ⊢
    rcases hpart2 with hcl | hlog
    · exact Or.inl hcl
    · right
      simp only [Bool.and_eq_true] at hlog ⊢
      rcases hlog with ⟨⟨hrA, hrN⟩, hcols⟩
      refine ⟨⟨hrA, hrN⟩, ?_⟩
      rw [List.all_eq_true] at hcols ⊢
      intro c hc
      have hcn : c < C.n := List.mem_range.mp hc
      have hgc : w.g.getD c 0 < C.n := permOK_lt hp1 hcn
      have hc' := hcols c hc
      rw [List.all_eq_true] at hc' ⊢
      intro j hj
      have hjk : j < C.k := List.mem_range.mp hj
      have hj' := hc' j hj
      simp only [hlabRow c hcn, hlabRow (w.g.getD c 0) hgc, hsuppRow (w.g.getD c 0) hgc] at hj'
      rw [mkFlagRow_get! C.k _ j hjk] at hj'
      rw [parityArr_eq _ (C.lab.getD (w.g.getD c 0) []) _ false (fun x hx =>
            mkFlagRow_get! C.k _ x (rowsOK_mem_lt hrA hjk hx))] at hj'
      rw [parityArr_eq _ (C.supp.getD (w.g.getD c 0) []) _ false (fun x hx =>
            mkFlagRow_get! C.m _ x (rowsOK_mem_lt hrN hjk hx))] at hj'
      simpa [Bool.false_xor] using hj'

theorem groupOKF_sound (E : Cols) (keys roots : Array Nat) (G : List SymW)
    (h : groupOKF E keys roots G = true) :
    groupOK E keys roots G = true := by
  unfold groupOKF at h
  unfold groupOK
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨hsym, hid⟩, hcomp⟩, hroots⟩, hcov⟩
  refine ⟨⟨⟨⟨?_, hid⟩, hcomp⟩, hroots⟩, hcov⟩
  rw [List.all_eq_true] at hsym ⊢
  exact fun w hw => symOKF_sound E false keys w (hsym w hw)

theorem groupQOKF_sound (E : Cols) (keys roots : Array Nat) (G : List SymW)
    (grp : Array Nat) (mem : Array (List Nat))
    (h : groupQOKF E keys roots G grp mem = true) :
    groupQOK E keys roots G grp mem = true := by
  unfold groupQOKF at h
  unfold groupQOK
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨groupOKF_sound E keys roots G h.1.1, h.1.2⟩, h.2⟩

#print axioms groupQOKF_sound
end CDCert.Code.ExecQSetupV2
