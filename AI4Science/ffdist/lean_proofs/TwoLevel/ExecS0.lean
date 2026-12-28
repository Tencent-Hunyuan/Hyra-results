/- X1 support: the executable slack-0 replay (`wipeX`) implies the frozen `derivWipe` (TwoLevelSpec v3). -/
import TwoLevel.ExecBasic
import TwoLevel.Spec
import CDCert.FastPack

open Matrix

namespace CDCert.TwoLevel
open CDCert CDCert.Fast Exec

section
variable (E : Cols) (hwf : E.WF)

/-- Coverage from the incidence table equals the matrix entry being 1. -/
lemma cov_iff {c d : ℕ} (hc : c < E.n) (hd : d < E.m) :
    cov (ofCols E) (incOf (ofCols E)) c d = decide (E.toMat.H ⟨d, hd⟩ ⟨c, hc⟩ = 1) := by
  unfold cov
  rw [incOf_get (ofCols E) c d hc hd]
  show ((if d ∈ E.supp.getD c [] then (1 : UInt8) else 0) == 1) =
    decide ((if d ∈ E.supp.getD c [] then (1 : ZMod 2) else 0) = 1)
  by_cases h : d ∈ E.supp.getD c []
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-! ### scanFix as a list computation -/

/-- The elements whose index (counted from j0) is not i. -/
def pick {α : Type} (i : ℕ) : ℕ → List α → List α
  | _, [] => []
  | j0, x :: xs => if j0 = i then pick i (j0 + 1) xs else x :: pick i (j0 + 1) xs

lemma scanFix_eq (M : Mx) (inc : ByteArray) (d i : ℕ) : ∀ (D : List (List ℕ)) (j0 : ℕ),
    scanFix M inc d i j0 D =
      if (pick i j0 D).all (fixedAt M inc d) then
        some ((pick i j0 D).foldr (fun Dj par => par != allCov M inc d Dj) false) else none := by
  intro D
  induction D with
  | nil => intro j0; simp [scanFix, pick]
  | cons Dj rest ih =>
    intro j0
    rw [scanFix, ih (j0 + 1)]
    by_cases hj : j0 = i
    · simp only [pick, hj, ↓reduceIte, beq_self_eq_true]
      split <;> simp_all
    · have hj' : (j0 == i) = false := by simpa using hj
      simp only [pick, hj, ↓reduceIte, hj', List.all_cons, List.foldr_cons]
      by_cases ha : (pick i (j0 + 1) rest).all (fixedAt M inc d) = true
      · rw [if_pos ha]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hf : fixedAt M inc d Dj = true
        · simp [hf, ha]
        · simp [hf]
      · rw [if_neg ha]; simp [ha]

lemma pick_eq' {α : Type} (d0 : α) (i : ℕ) : ∀ (D : List α) (j0 : ℕ),
    pick i j0 D = ((List.range' j0 D.length).filter (fun j => j ≠ i)).map (fun j => D.getD (j - j0) d0) := by
  intro D
  induction D with
  | nil => intro j0; simp [pick]
  | cons x xs ih =>
    intro j0
    rw [List.length_cons, List.range'_succ, List.filter_cons, pick, ih (j0 + 1)]
    have hshift : ((List.range' (j0 + 1) xs.length).filter (fun j => j ≠ i)).map (fun j => xs.getD (j - (j0 + 1)) d0)
        = ((List.range' (j0 + 1) xs.length).filter (fun j => j ≠ i)).map (fun j => (x :: xs).getD (j - j0) d0) := by
      apply List.map_congr_left
      intro j hj
      have hj' := (List.mem_filter.mp hj).1
      rw [List.mem_range'_1] at hj'
      have : j - j0 = (j - (j0 + 1)) + 1 := by omega
      rw [this, List.getD_cons_succ]
    by_cases hj : j0 = i
    · subst hj
      simp only [↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true]
      simpa using hshift
    · simp only [hj, ↓reduceIte, ne_eq, not_false_eq_true, decide_true, List.map_cons, Nat.sub_self,
        List.getD_cons_zero]
      simpa using hshift

lemma pick_eq {α : Type} (d0 : α) (i : ℕ) (D : List α) :
    pick i 0 D = ((List.range D.length).filter (fun j => j ≠ i)).map (fun j => D.getD j d0) := by
  rw [pick_eq' d0 i D 0, List.range_eq_range']
  simp

lemma foldr_xor_eq (p : List ℕ → Bool) : ∀ L : List (List ℕ),
    L.foldr (fun Dj par => par != p Dj) false = ((L.filter p).length % 2 == 1) := by
  intro L
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, ih, List.filter_cons]
    by_cases hx : p x = true
    · rw [if_pos hx, hx, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one (xs.filter p).length with h | h <;> simp [h, Nat.succ_mod_two_eq_one_iff]
    · rw [if_neg hx]; simp [hx]


end

/-! ### stepX / termX / wipeX against applyStep / terminalOK / derivWipe -/

def valD {n : ℕ} (D : List (List (Fin n))) : List (List ℕ) := D.map (List.map Fin.val)

section Sim
variable {E : Cols} (sel : Finset (Fin E.n)) (synd : ByteArray)
  (hsynd : ∀ d (hd : d < E.m), synd.get! d = if (E.toMat.H *ᵥ ind sel) ⟨d, hd⟩ ≠ 0 then 1 else 0)
include hsynd

lemma tgt_eq {d : ℕ} (hd : d < E.m) :
    (synd.get! d == 1) = decide ((E.toMat.H *ᵥ ind sel) (⟨d, hd⟩ : Fin E.toMat.m) ≠ 0) := by
  rw [hsynd d hd]; split <;> simp_all

omit hsynd in
lemma allpos_val {d : ℕ} (hd : d < E.m) (Dj : List (Fin E.n)) :
    (Dj.map Fin.val).all (fun c => cov (ofCols E) (incOf (ofCols E)) c d) =
      Dj.all (fun c => decide (E.toMat.H (⟨d, hd⟩ : Fin E.toMat.m) c = 1)) := by
  induction Dj with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.all_cons, ih, cov_iff E c.2 hd, Fin.eta]; try rfl

omit hsynd in
lemma allneg_val {d : ℕ} (hd : d < E.m) (Dj : List (Fin E.n)) :
    (Dj.map Fin.val).all (fun c => !cov (ofCols E) (incOf (ofCols E)) c d) =
      Dj.all (fun c => !decide (E.toMat.H (⟨d, hd⟩ : Fin E.toMat.m) c = 1)) := by
  induction Dj with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.all_cons, ih, cov_iff E c.2 hd, Fin.eta]; try rfl

omit hsynd in
lemma fixedAt_val {d : ℕ} (hd : d < E.m) (Dj : List (Fin E.n)) :
    fixedAt (ofCols E) (incOf (ofCols E)) d (Dj.map Fin.val) =
      (Dj.all (fun c => decide (E.toMat.H (⟨d, hd⟩ : Fin E.toMat.m) c = 1)) ||
        Dj.all (fun c => !decide (E.toMat.H (⟨d, hd⟩ : Fin E.toMat.m) c = 1))) := by
  unfold fixedAt
  rw [allpos_val hd Dj, allneg_val hd Dj]

omit hsynd in
lemma allCov_val {d : ℕ} (hd : d < E.m) (Dj : List (Fin E.n)) :
    allCov (ofCols E) (incOf (ofCols E)) d (Dj.map Fin.val) =
      (!Dj.isEmpty && Dj.all (fun c => decide (E.toMat.H (⟨d, hd⟩ : Fin E.toMat.m) c = 1))) := by
  unfold allCov
  rw [allpos_val hd Dj, List.isEmpty_map]

omit hsynd in
lemma getD_valD {n : ℕ} (D : List (List (Fin n))) (j : ℕ) : (valD D).getD j [] = (D.getD j []).map Fin.val := by
  unfold valD
  rw [show ([] : List ℕ) = List.map Fin.val [] from rfl, List.getD_map]

lemma stepX_eq {d : ℕ} (hd : d < E.m) (i : ℕ) (D : List (List (Fin E.n))) :
    stepX (ofCols E) (incOf (ofCols E)) synd (valD D) (d, i) =
      (applyStep E.toMat sel D ((⟨d, hd⟩ : Fin E.toMat.m), i)).map valD := by
  unfold stepX applyStep
  simp only
  have hlen : (valD D).length = D.length := by simp [valD]
  rw [scanFix_eq, pick_eq [] i, hlen]
  have hothers : ((List.range D.length).filter (fun j => j ≠ i)).map (fun j => (valD D).getD j []) =
      ((List.range D.length).filter (fun j => j ≠ i)).map (fun j => (D.getD j []).map Fin.val) := by
    apply List.map_congr_left; intro j _; exact getD_valD D j
  rw [hothers, List.all_map, foldr_xor_eq, List.filter_map, List.length_map]
  have hfx : ∀ j, (fixedAt (ofCols E) (incOf (ofCols E)) d ∘ fun j => (D.getD j []).map Fin.val) j =
      ((D.getD j []).all (fun c => decide (E.toMat.H ⟨d, hd⟩ c = 1)) ||
        (D.getD j []).all (fun c => !decide (E.toMat.H ⟨d, hd⟩ c = 1))) := fun j => fixedAt_val hd _
  have hac : ∀ j, (allCov (ofCols E) (incOf (ofCols E)) d ∘ fun j => (D.getD j []).map Fin.val) j =
      (!(D.getD j []).isEmpty && (D.getD j []).all (fun c => decide (E.toMat.H ⟨d, hd⟩ c = 1))) := fun j => allCov_val hd _
  simp only [funext hfx, funext hac]
  by_cases hi : i < D.length
  · by_cases hall : ((List.range D.length).filter (fun j => j ≠ i)).all (fun j =>
        ((D.getD j []).all (fun c => decide (E.toMat.H ⟨d, hd⟩ c = 1)) ||
          (D.getD j []).all (fun c => !decide (E.toMat.H ⟨d, hd⟩ c = 1)))) = true
    · rw [if_pos hi, if_pos hall, if_pos ⟨hi, hall⟩]
      simp only [Option.map_some]
      congr 1
      rw [getD_valD]
      unfold valD
      rw [List.map_set]
      congr 1
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro c _
      simp only [Function.comp_apply]
      rw [cov_iff E c.2 hd, tgt_eq sel synd hsynd hd, Fin.eta]
      try rfl
    · rw [if_pos hi, if_neg hall, if_neg (fun h => hall h.2)]; rfl
  · rw [if_neg hi, if_neg (fun h => hi h.1)]; rfl

lemma fold_eq : ∀ (stepsF : List (Fin E.toMat.m × ℕ)) (D : List (List (Fin E.n))),
    (stepsF.map (fun p => (p.1.val, p.2))).foldlM (stepX (ofCols E) (incOf (ofCols E)) synd) (valD D) =
      (stepsF.foldlM (applyStep E.toMat sel) D).map valD := by
  intro stepsF
  induction stepsF with
  | nil => intro D; rfl
  | cons p rest ih =>
    intro D
    simp only [List.map_cons, List.foldlM_cons]
    have h1 := stepX_eq sel synd hsynd (d := p.1.val) p.1.2 p.2 D
    rw [Fin.eta] at h1
    rw [h1]
    cases happ : applyStep E.toMat sel D p with
    | none => simp
    | some D1 => simp only [Option.map_some]; exact ih D1

lemma termX_eq {td : ℕ} (htd : td < E.m) (D : List (List (Fin E.n))) :
    termX (ofCols E) (incOf (ofCols E)) synd (valD D) td = terminalOK E.toMat sel D (⟨td, htd⟩ : Fin E.toMat.m) := by
  unfold termX terminalOK valD
  simp only
  rw [List.all_map, List.filter_map, List.length_map, tgt_eq sel synd hsynd htd]
  have hf1 : (fixedAt (ofCols E) (incOf (ofCols E)) td ∘ List.map Fin.val) = fun Dj : List (Fin E.n) =>
      ((Dj.all fun c => decide (E.toMat.H (⟨td, htd⟩ : Fin E.toMat.m) c = 1)) ||
        Dj.all fun c => !decide (E.toMat.H (⟨td, htd⟩ : Fin E.toMat.m) c = 1)) := funext (fun Dj => fixedAt_val htd Dj)
  have hf2 : (allCov (ofCols E) (incOf (ofCols E)) td ∘ List.map Fin.val) = fun Dj : List (Fin E.n) =>
      (!Dj.isEmpty && Dj.all fun c => decide (E.toMat.H (⟨td, htd⟩ : Fin E.toMat.m) c = 1)) :=
    funext (fun Dj => allCov_val htd Dj)
  rw [hf1, hf2]
  rfl

end Sim

/-- **The S0 bridge.** If the state's syndrome bytes and availability represent (sel, avail), an accepted
executable replay is an accepted frozen derivation. -/
theorem wipeX_sound {E : Cols} (sel avail : Finset (Fin E.n)) (st : St1)
    (hsynd : ∀ d (hd : d < E.m), st.synd.get! d = if (E.toMat.H *ᵥ ind sel) ⟨d, hd⟩ ≠ 0 then 1 else 0)
    (havail : ∀ d, ((ofCols E).touch.getD d []).filter (fun c => st.avail.get! c == 1) = (E.toMat.nbrs avail d).map Fin.val)
    (ds : List ℕ) (steps : List (ℕ × ℕ)) (td : ℕ)
    (h : wipeX (ofCols E) (incOf (ofCols E)) st ds steps td = true) :
    ∃ (hs : ∀ st ∈ steps, st.1 < E.toMat.m) (ht : td < E.toMat.m),
      derivWipe E.toMat sel avail ds (steps.attach.map (fun ⟨st, h⟩ => (⟨st.1, hs st h⟩, st.2))) ⟨td, ht⟩ = true := by
  unfold wipeX at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨htd, hsteps⟩, hfold⟩ := h
  have htd' : td < E.m := of_decide_eq_true htd
  have hs : ∀ st ∈ steps, st.1 < E.toMat.m := fun s hs => of_decide_eq_true (List.all_eq_true.mp hsteps s hs)
  refine ⟨hs, htd', ?_⟩
  set stepsF := steps.attach.map (fun ⟨st, h⟩ => ((⟨st.1, hs st h⟩ : Fin E.toMat.m), st.2)) with hF
  have hback : stepsF.map (fun p => (p.1.val, p.2)) = steps := by
    rw [hF, List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val steps]
    apply List.map_congr_left
    intro x _
    rfl
  have hinit : ds.map (fun d => ((ofCols E).touch.getD d []).filter (fun c => st.avail.get! c == 1)) =
      valD (ds.map (E.toMat.nbrs avail)) := by
    unfold valD; rw [List.map_map]; apply List.map_congr_left; intro d _; exact havail d
  rw [hinit, ← hback] at hfold
  erw [fold_eq sel st.synd hsynd stepsF] at hfold
  unfold derivWipe
  cases hD : stepsF.foldlM (applyStep E.toMat sel) (ds.map (E.toMat.nbrs avail)) with
  | none => rw [hD] at hfold; simp at hfold
  | some D =>
    rw [hD] at hfold
    simp only [Option.map_some] at hfold
    simp only
    rw [← termX_eq sel st.synd hsynd htd' D]
    have hany : (valD D).any (·.isEmpty) = D.any (·.isEmpty) := by
      unfold valD; rw [List.any_map]; congr 1; funext Dj; simp
    rw [← hany]
    exact hfold

end CDCert.TwoLevel
