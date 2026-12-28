/- Proofs of P1, P2 (PunctSpec.lean). -/
import CDCert.PunctSpec
import CDCert.StreamProof

open Matrix

namespace CDCert

lemma foldl_setTrue_get (n : ℕ) : ∀ (l : List ℕ) (a : Array Bool), a.size = n → ∀ c < n,
    (l.foldl (fun a c => a.setIfInBounds c true) a).getD c false = (a.getD c false || decide (c ∈ l)) := by
  intro l
  induction l with
  | nil => intro a _ c _; simp
  | cons d l ih =>
    intro a ha c hc
    simp only [List.foldl_cons]
    rw [ih _ (by rw [Array.size_setIfInBounds, ha]) c hc]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, List.mem_cons]
    by_cases h : d = c
    · subst h; simp [ha, hc]
    · simp [h, Ne.symm h]

lemma keptMask_get (n : ℕ) (u : Array ℕ) (c : ℕ) (hc : c < n) : (keptMask n u).getD c false = decide (c ∈ u.toList) := by
  unfold keptMask
  rw [foldl_setTrue_get n u.toList _ Array.size_replicate c hc]
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hc]

lemma nodupNatGo_sound : ∀ (l : List ℕ) (seen : Array Bool), (∀ x ∈ l, x < seen.size) →
    nodupNatGo l seen = true → l.Nodup ∧ ∀ c ∈ l, seen.getD c false = false
  | [], _, _, _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | c :: cs, seen, hlt, h => by
    simp only [nodupNatGo, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hc : c < seen.size := hlt c (List.mem_cons_self ..)
    obtain ⟨hnd, hall⟩ := nodupNatGo_sound cs _ (fun x hx => by rw [Array.size_setIfInBounds]; exact hlt x (List.mem_cons_of_mem _ hx)) h.2
    have hget : ∀ x, (seen.setIfInBounds c true).getD x false = if c = x then true else seen.getD x false := by
      intro x
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases hx : c = x
      · subst hx; simp [hc]
      · simp [hx]
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun x hx => ?_⟩
    · have := hall c hm; rw [hget c] at this; simp at this
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · have := hall x hx; rw [hget x] at this
        by_cases hcx : c = x
        · simp [hcx] at this
        · simpa [hcx] using this

lemma xor_aux (P : Prop) [Decidable P] (s : ZMod 2) (b : Bool) :
    (b ^^ decide P ^^ decide (s ≠ 0)) = (b ^^ decide ((if P then (1 : ZMod 2) else 0) + s ≠ 0)) := by
  by_cases h : P
  · rw [if_pos h]; fin_cases s <;> cases b <;> simp [h] <;> decide
  · rw [if_neg h, zero_add]; cases b <;> simp [h]

/-- Sum of toggles: the bit of column `c` is the parity of the number of listed rows whose incidence list holds `c`. -/
lemma foldl_toggle_get (touchF : Array (List ℕ)) (n : ℕ) (hT : ∀ r, (touchF.getD r []).Nodup ∧ ∀ c ∈ touchF.getD r [], c < n) :
    ∀ (rows : List ℕ) (a : Array Bool), a.size = n → ∀ c,
    (rows.foldl (fun a r => toggle a (touchF.getD r [])) a).getD c false =
      xor (a.getD c false) (decide ((rows.map (fun r => if c ∈ touchF.getD r [] then (1 : ZMod 2) else 0)).sum ≠ 0)) := by
  intro rows
  induction rows with
  | nil => intro a _ c; simp
  | cons r rows ih =>
    intro a ha c
    simp only [List.foldl_cons]
    rw [ih _ (by rw [size_toggle, ha]) c, getD_toggle _ _ (hT r).1 (fun d hd => ha ▸ (hT r).2 d hd)]
    simp only [List.map_cons, List.sum_cons]
    exact xor_aux _ _ _

theorem stmt_punctSound : Stmt_punctSound := by
  intro Hf Hp u N W hok hD x hx y hy hy0
  unfold punctOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨hwf, hwfp⟩, hN⟩, hus⟩, hulim⟩, hund0⟩, hrow⟩ := hok
  have hund : u.toList.Nodup := by
    refine (nodupNatGo_sound u.toList _ (fun x hx => ?_) hund0).1
    rw [Array.size_replicate]; rw [Array.all_eq_true_iff_forall_mem] at hulim
    simpa using hulim x (by simpa using hx)
  have hult : ∀ c' < Hp.n, u.getD c' 0 < Hf.n := by
    intro c' hc'; rw [Array.all_eq_true_iff_forall_mem] at hulim
    have hm : u.getD c' 0 ∈ u := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hus]; exact hc')]
      exact Array.getElem_mem _
    simpa using hulim _ hm
  -- the embedding of kept coordinates
  let uE : Fin Hp.n ↪ Fin Hf.n := ⟨fun c' => ⟨u.getD c'.val 0, hult c'.val c'.2⟩, by
    intro a b hab
    simp only [Fin.mk.injEq] at hab
    have ha : a.val < u.toList.length := by simp [hus]
    have hb : b.val < u.toList.length := by simp [hus]
    have := (List.Nodup.getElem_inj_iff hund (i := a.val) (j := b.val) (hi := ha) (hj := hb)).1
      (by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show a.val < u.size by rw [hus]; exact a.2),
        Array.getElem?_eq_getElem (show b.val < u.size by rw [hus]; exact b.2)] using hab)
    exact Fin.ext this⟩
  -- the combination matrix
  let Nm : Matrix (Fin Hp.toMat.m) (Fin Hf.toMat.m) (ZMod 2) := fun i r => if r.val ∈ N.getD i.val [] then 1 else 0
  set touchF : Array (List ℕ) := Hf.touch.map (fun l => l.map Fin.val)
  have hT : ∀ r, (touchF.getD r []).Nodup ∧ ∀ c ∈ touchF.getD r [], c < Hf.n := by
    intro r
    simp only [touchF, Cols.touch, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_ofFn]
    split
    · simp only [Option.map_some, Option.getD_some]
      refine ⟨((List.nodup_finRange _).filter _).map Fin.val_injective, fun c hc => ?_⟩
      obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc; exact c'.2
    · simp
  have hmem : ∀ (r : ℕ) (hr : r < Hf.m) (c : Fin Hf.n), (c.val ∈ touchF.getD r []) ↔ r ∈ Hf.supp.getD c.val [] := by
    intro r hr c
    simp only [touchF, Cols.touch, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_ofFn, dif_pos hr,
      Option.map_some, Option.getD_some, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨c', h, hc'⟩; rw [← Fin.ext hc']; exact h
    · intro h; exact ⟨c, h, rfl⟩
  have hsum : ∀ (l : List ℕ) (P : ℕ → Prop) [DecidablePred P],
      (l.map (fun r => if P r then (1 : ZMod 2) else 0)).sum = ((l.filter (fun r => decide (P r))).length : ZMod 2) := by
    intro l P _
    induction l with
    | nil => simp
    | cons a l ih => by_cases h : P a <;> simp [h, ih, List.filter_cons]; ring
  have hNH : ∀ (i : Fin Hp.m) (c : Fin Hf.n), (Nm * Hf.toMat.H) i c =
      ((N.getD i.val []).map (fun r => if c.val ∈ touchF.getD r [] then (1 : ZMod 2) else 0)).sum := by
    intro i c
    rw [Matrix.mul_apply]
    obtain ⟨hnd, hlt⟩ := Cols.rowsOK_spec hN i.val i.2
    have e1 := sum_list_indicator (k := Hf.m) (N.getD i.val []) hnd hlt (fun r => r ∈ Hf.supp.getD c.val [])
    rw [hsum]
    have e3 : (N.getD i.val []).filter (fun r => decide (c.val ∈ touchF.getD r [])) =
        (N.getD i.val []).filter (fun r => decide (r ∈ Hf.supp.getD c.val [])) :=
      List.filter_congr (fun r hr => by rw [decide_eq_decide]; exact hmem r (hlt r hr) c)
    rw [e3, ← e1]
    rfl
  have hv : ∀ (i : Fin Hp.m) (c : Fin Hf.n),
      (rowSum touchF Hf.n (N.getD i.val [])).getD c.val false = decide ((Nm * Hf.toMat.H) i c ≠ 0) := by
    intro i c
    unfold rowSum
    rw [foldl_toggle_get touchF Hf.n hT _ _ Array.size_replicate, hNH]
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, c.2]
  have hU : ∀ i c', (Nm * Hf.toMat.H) i (uE c') = Hp.toMat.H i c' := by
    intro i c'
    have h1 := (hrow i.val i.2).1 c'.val c'.2
    have h2 := hv i (uE c')
    simp only [uE, Function.Embedding.coeFn_mk] at h2
    rw [h2] at h1
    rw [Cols.H_eq]
    have hc : (Hp.supp.getD c'.val []).contains i.val = decide (i.val ∈ Hp.supp.getD c'.val []) := by simp
    rw [hc, decide_eq_decide] at h1
    generalize (Nm * Hf.toMat.H) i (uE c') = a at h1 ⊢
    by_cases hm : i.val ∈ Hp.supp.getD c'.val []
    · rw [if_pos hm]; have := h1.2 hm; exact zmod2_ne_zero this
    · rw [if_neg hm]; by_contra hne; exact hm (h1.1 hne)
  have hP : ∀ i c, c ∉ Set.range uE → (Nm * Hf.toMat.H) i c = 0 := by
    intro i c hc
    have h1 := (hrow i.val i.2).2 c.val c.2
    rw [keptMask_get Hf.n u c.val c.2, hv i c] at h1
    rcases h1 with h1 | h1
    · exfalso; apply hc
      have hm := of_decide_eq_true h1
      obtain ⟨j, hj, hjc⟩ := List.mem_iff_getElem.mp hm
      have hj' : j < Hp.n := by simpa [hus] using hj
      refine ⟨⟨j, hj'⟩, Fin.ext ?_⟩
      simp only [uE, Function.Embedding.coeFn_mk]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show j < u.size by rw [hus]; exact hj')] at hjc ⊢
      exact hjc
    · by_contra hne; rw [decide_eq_true hne] at h1; exact Bool.noConfusion h1
  have key := stmt_puncture Hf.m Hf.n Hp.m Hp.n Hf.toMat.H Hp.toMat.H uE Nm W hU hP hD x hx
  have hyx : y = x ∘ uE := by
    funext c'; exact hy c' (hult c'.val c'.2)
  rw [hyx] at hy0 ⊢
  exact key hy0

theorem stmt_streamPunctSound : Stmt_streamPunctSound := by
  intro Hf Hp u N W keys roots G token chunk hok hplan hall x hx y hy hy0
  exact stmt_punctSound Hf Hp u N W hok (Fast.stmt_streamSoundCl Hp W keys roots G token chunk hplan hall) x hx y hy hy0

end CDCert
