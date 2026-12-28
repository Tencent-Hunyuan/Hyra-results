/-
FFDistProofs/RingReduction.lean

Formal Lean 4 proof of Theorem `thm:ring-threshold` (All-rounds ring reduction
and threshold, Appendix A.3):
 1. `ring_lower_bound`: For every `T, p ≥ 1`, folding an open `T`-round fault
 history modulo `p` preserves logical signature without increasing weight,
 proving `RingDistGt p W → OpenDistGt T W` (i.e., `D_B(o, T) ≥ d_ring(o, p)`).
 2. `ring_unroll_lt`: Any period-`w` ring logical of weight `< w` has an empty
 round (pigeonhole principle); cutting there yields a valid open logical on
 `w - 1` rounds (or `1` round for `w = 1`), and padding extends to any
 `T ≥ w - 1` (for `w ≥ 2`).
 3. `ring_threshold_iff` and `ring_threshold_finite_iff`:
 `d_∞ ≥ w ↔ d_ring(w) ≥ w`
 and for `w ≥ 2`, `T ≥ w - 1`:
 `D_B(o, T) ≥ w ↔ d_ring(w) ≥ w`.
-/
import Mathlib

open Matrix BigOperators

namespace FFDistProofs.RingReduction

/-- Repeated CSS memory round model over `𝔽₂`:
 a finite-alphabet or abstract round-fault space `F` with additive data-error
 `g`, zero-incoming check perturbation `s`, logical map `L`, check map `H`,
 and non-negative subadditive weight `w` (`w 0 = 0`, `w (a + b) ≤ w a + w b`,
 `w a = 0 → a = 0`).
 (In a CSS memory circuit, `F` is the `𝔽₂`-vector space of round fault
 vectors with Hamming weight, or any additive multiset/subadditive cost.) -/
structure RoundModel where
  n : ℕ
  m : ℕ
  k : ℕ
  H : Matrix (Fin m) (Fin n) (ZMod 2)
  L : Matrix (Fin k) (Fin n) (ZMod 2)
  F : Type
  [addCommMonoid : AddCommMonoid F]
  g : F →+ (Fin n → ZMod 2)
  s : F →+ (Fin m → ZMod 2)
  wt : F → ℕ
  wt_zero : wt 0 = 0
  wt_add_le : ∀ a b, wt (a + b) ≤ wt a + wt b
  eq_zero_of_wt_zero : ∀ a, wt a = 0 → a = 0

attribute [instance] RoundModel.addCommMonoid

namespace RoundModel
variable (M : RoundModel)

/-- Outgoing round syndrome `t(f) = H *ᵥ g(f) + s(f)`, linear in `f`. -/
def t (f : M.F) : Fin M.m → ZMod 2 := M.H *ᵥ M.g f + M.s f

theorem t_zero : M.t 0 = 0 := by
  simp [t]

theorem t_add (a b : M.F) : M.t (a + b) = M.t a + M.t b := by
  simp only [t, map_add, Matrix.mulVec_add]
  abel

theorem t_sum {ι : Type*} (S : Finset ι) (f : ι → M.F) :
    M.t (∑ i ∈ S, f i) = ∑ i ∈ S, M.t (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [t_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, t_add, ih]

theorem wt_sum_le {ι : Type*} (S : Finset ι) (f : ι → M.F) :
    M.wt (∑ i ∈ S, f i) ≤ ∑ i ∈ S, M.wt (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [wt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (M.wt_add_le _ _) (Nat.add_le_add_left ih _)

/-- Total fault weight of a `T`-round history. -/
def histWt {T : ℕ} (h : Fin T → M.F) : ℕ := ∑ r : Fin T, M.wt (h r)

/-- Total logical signature of a `T`-round history. -/
def histLog {T : ℕ} (h : Fin T → M.F) : Fin M.k → ZMod 2 :=
  ∑ r : Fin T, M.L *ᵥ M.g (h r)

/-- An undetected open `T`-round logical history (Eq. `eq:open-rounds`):
 `s_0 = 0`, `s_r + t_{} = 0` for `1 ≤ r < T`, `t_{T-1} = 0`, and `∑ L g_r ≠ 0`. -/
structure OpenLogical (T : ℕ) (hT : 0 < T) where
  hist : Fin T → M.F
  start_zero : M.s (hist ⟨0, hT⟩) = 0
  step_zero : ∀ r : ℕ, (hr0 : 0 < r) → (hr : r < T) →
    M.s (hist ⟨r, hr⟩) + M.t (hist ⟨r - 1, by omega⟩) = 0
  end_zero : M.t (hist ⟨T - 1, by omega⟩) = 0
  log_nz : M.histLog hist ≠ 0

/-- An undetected period-`p` ring logical history:
 `s_i + t_{(i - 1) mod p} = 0` for all `i : Fin p`, and `∑ L g_i ≠ 0`. -/
structure RingLogical (p : ℕ) (hp : 0 < p) where
  hist : Fin p → M.F
  ring_zero : ∀ i : Fin p,
    M.s (hist i) + M.t (hist ⟨(i.val + p - 1) % p, Nat.mod_lt _ hp⟩) = 0
  log_nz : M.histLog hist ≠ 0

/-- Open `T`-round distance exceeds `W`: every open logical has weight `> W`. -/
def OpenDistGt (T : ℕ) (hT : 0 < T) (W : ℕ) : Prop :=
  ∀ h : M.OpenLogical T hT, W < M.histWt h.hist

/-- Period-`p` ring distance exceeds `W`: every ring logical has weight `> W`. -/
def RingDistGt (p : ℕ) (hp : 0 < p) (W : ℕ) : Prop :=
  ∀ h : M.RingLogical p hp, W < M.histWt h.hist

/-! ## 1. Folding an open `T`-round history onto a period-`p` ring -/

/-- Fold a `T`-round history modulo `p` by summing rounds `r ≡ i (mod p)`. -/
def foldHist {T p : ℕ} (h : Fin T → M.F) : Fin p → M.F :=
  fun i => ∑ r ∈ Finset.univ.filter (fun r : Fin T => r.val % p = i.val), h r

theorem foldHist_wt_le {T p : ℕ} (hp : 0 < p) (h : Fin T → M.F) :
    M.histWt (M.foldHist (p := p) h) ≤ M.histWt h := by
  classical
  unfold histWt foldHist
  calc ∑ i : Fin p, M.wt (∑ r ∈ Finset.univ.filter (fun r : Fin T => r.val % p = i.val), h r)
      ≤ ∑ i : Fin p, ∑ r ∈ Finset.univ.filter (fun r : Fin T => r.val % p = i.val), M.wt (h r) :=
        Finset.sum_le_sum (fun i _ => M.wt_sum_le _ _)
    _ = ∑ r : Fin T, M.wt (h r) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun r : Fin T => (⟨r.val % p, Nat.mod_lt _ hp⟩ : Fin p))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl))
        ext r
        simp [Fin.ext_iff]

theorem foldHist_log_eq {T p : ℕ} (hp : 0 < p) (h : Fin T → M.F) :
    M.histLog (M.foldHist (p := p) h) = M.histLog h := by
  classical
  unfold histLog foldHist
  have hterm : ∀ i : Fin p,
      M.L *ᵥ M.g (∑ r ∈ Finset.univ.filter (fun r : Fin T => r.val % p = i.val), h r) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin T => r.val % p = i.val), M.L *ᵥ M.g (h r) := by
    intro i
    rw [map_sum, Matrix.mulVec_sum]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun r : Fin T => (⟨r.val % p, Nat.mod_lt _ hp⟩ : Fin p))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl))
  ext r
  simp [Fin.ext_iff]

/-- Key algebraic identity: folding an open undetected history modulo `p`
 satisfies the period-`p` ring detector equations. -/
theorem foldOpen_ring_zero {T p : ℕ} (hT : 0 < T) (hp : 0 < p)
    (h : M.OpenLogical T hT) (i : Fin p) :
    M.s (M.foldHist (p := p) h.hist i) +
      M.t (M.foldHist (p := p) h.hist ⟨(i.val + p - 1) % p, Nat.mod_lt _ hp⟩) = 0 := by
  classical
  unfold foldHist
  rw [map_sum, M.t_sum]
  -- Define boundary-extended `s'` and `t'` on `Fin (T + 1)`:
  -- for `u = 0`: `s' 0 = s(h 0) = 0`, `t' 0 = 0`;
  -- for `1 ≤ u < T`: `s' u = s(h u)`, `t' u = t(h (u - 1))`;
  -- for `u = T`: `s' T = 0`, `t' T = t(h (T - 1)) = 0`.
  -- Every `u : Fin (T + 1)` satisfies `s' u + t' u = 0`!
  let sExt : Fin (T + 1) → (Fin M.m → ZMod 2) := fun u =>
    if hu : u.val < T then M.s (h.hist ⟨u.val, hu⟩) else 0
  let tExt : Fin (T + 1) → (Fin M.m → ZMod 2) := fun u =>
    if hu : 0 < u.val then M.t (h.hist ⟨u.val - 1, by omega⟩) else 0
  have hpair : ∀ u : Fin (T + 1), sExt u + tExt u = 0 := by
    intro u
    by_cases h0 : u.val = 0
    · simp only [sExt, tExt, h0, hT, ↓reduceDIte, lt_self_iff_false, add_zero]
      exact h.start_zero
    · by_cases hlt : u.val < T
      · simp only [sExt, tExt, hlt, ↓reduceDIte, Nat.pos_of_ne_zero h0]
        exact h.step_zero u.val (Nat.pos_of_ne_zero h0) hlt
      · have hEq : u.val = T := by omega
        simp only [sExt, tExt, hEq, lt_self_iff_false, ↓reduceDIte, hT, zero_add]
        exact h.end_zero
  let idxSet : Finset (Fin (T + 1)) :=
    Finset.univ.filter (fun u : Fin (T + 1) => u.val % p = i.val)
  have hsumZero : ∑ u ∈ idxSet, (sExt u + tExt u) = 0 :=
    Finset.sum_eq_zero (fun u _ => hpair u)
  rw [Finset.sum_add_distrib] at hsumZero
  -- Match the `sExt` sum with the `s` sum on `Fin T`
  have hsEq : ∑ r ∈ Finset.univ.filter (fun r : Fin T => r.val % p = i.val), M.s (h.hist r) =
      ∑ u ∈ idxSet, sExt u := by
    symm
    refine Finset.sum_bij_ne_zero
      (fun u _ hu => (⟨u.val, by by_contra hge; simp [sExt, hge] at hu⟩ : Fin T))
      (fun u hu hnz => by
        simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu)
      (fun u1 _ _ u2 _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun r hr hnz => by
        refine ⟨⟨r.val, by omega⟩, ?_, ?_, by ext; rfl⟩
        · simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact hr
        · simp [sExt, r.2, hnz])
      (fun u _ hnz => by
        have hlt : u.val < T := by by_contra hge; simp [sExt, hge] at hnz
        simp [sExt, hlt])
  -- Match the `tExt` sum with the `t` sum on `Fin T` shifted by `u = r + 1`
  have hmod : ∀ r : ℕ, (r + 1) % p = i.val ↔ r % p = (i.val + p - 1) % p := by
    intro r
    have hi : i.val < p := i.2
    constructor
    · intro h1
      have : (r + 1 + (p - 1)) % p = (i.val + (p - 1)) % p := by
        rw [Nat.add_mod (r + 1), h1, Nat.add_mod_mod]
      have hL : r + 1 + (p - 1) = r + p := by omega
      have hR : i.val + (p - 1) = i.val + p - 1 := by omega
      rw [hL, Nat.add_mod_right, hR] at this
      exact this
    · intro h2
      have : (r + 1) % p = ((i.val + p - 1) + 1) % p := by
        rw [Nat.add_mod r, h2, ← Nat.add_mod]
      have hR : (i.val + p - 1) + 1 = i.val + p := by omega
      rw [hR, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at this
      exact this
  have htpos : ∀ u : Fin (T + 1), tExt u ≠ 0 → 0 < u.val := by
    intro u hu
    by_contra hle
    have h0 : tExt u = 0 := dif_neg hle
    exact hu h0
  have htEq : ∑ r ∈ Finset.univ.filter (fun r : Fin T => r.val % p = (i.val + p - 1) % p),
        M.t (h.hist r) = ∑ u ∈ idxSet, tExt u := by
    symm
    refine Finset.sum_bij_ne_zero
      (fun u _ hu => (⟨u.val - 1, by have := htpos u hu; omega⟩ : Fin T))
      (fun u hu hnz => by
        have hpos := htpos u hnz
        simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hu1 : u.val - 1 + 1 = u.val := by omega
        exact (hmod (u.val - 1)).mp (by rw [hu1]; exact hu))
      (fun u1 _ h1 u2 _ h2 heq => by
        have hp1 := htpos u1 h1
        have hp2 := htpos u2 h2
        have hv : u1.val - 1 = u2.val - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun r hr hnz => by
        refine ⟨⟨r.val + 1, by omega⟩, ?_, ?_, by ext; simp⟩
        · simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact (hmod r.val).mpr hr
        · simp [tExt, hnz])
      (fun u _ hnz => by
        have hpos := htpos u hnz
        exact dif_pos hpos)
  rw [hsEq, htEq]
  exact hsumZero

/-- Fold any open `T`-round logical into a period-`p` ring logical of no greater weight. -/
def foldOpen {T p : ℕ} (hT : 0 < T) (hp : 0 < p) (h : M.OpenLogical T hT) :
    M.RingLogical p hp where
  hist := M.foldHist (p := p) h.hist
  ring_zero := M.foldOpen_ring_zero hT hp h
  log_nz := by rw [M.foldHist_log_eq hp]; exact h.log_nz

/-- **Theorem `thm:ring-threshold`, Eq. `eq:ring-lower`**:
 For every `T, p ≥ 1`, `RingDistGt p W → OpenDistGt T W` (i.e., `D_B(o, T) ≥ d_ring(o, p)`). -/
theorem ring_lower_bound {T p : ℕ} (hT : 0 < T) (hp : 0 < p) (W : ℕ)
    (hring : M.RingDistGt p hp W) : M.OpenDistGt T hT W := by
  intro h
  have h1 := hring (M.foldOpen hT hp h)
  have h2 := M.foldHist_wt_le hp h.hist
  exact lt_of_lt_of_le h1 h2

/-! ## 2. Unrolling a light period-`w` ring logical into an open history -/

/-- Pigeonhole principle: a `w`-round history of total weight `< w` has an empty round. -/
theorem exists_empty_round {w : ℕ} (h : Fin w → M.F) (hlt : M.histWt h < w) :
    ∃ i0 : Fin w, h i0 = 0 := by
  by_contra hno
  push Not at hno
  have hpos : ∀ i : Fin w, 1 ≤ M.wt (h i) := by
    intro i
    by_contra h0
    have hwt0 : M.wt (h i) = 0 := by omega
    exact hno i (M.eq_zero_of_wt_zero _ hwt0)
  have hge : w ≤ M.histWt h := by
    unfold histWt
    calc w = ∑ _i : Fin w, 1 := by simp
      _ ≤ ∑ i : Fin w, M.wt (h i) := Finset.sum_le_sum (fun i _ => hpos i)
  omega

/-- Cutting a period-`w` ring logical (`w ≥ 2`) at an empty round `i0` and padding
 to any `T ≥ w - 1` produces a valid open `T`-round logical of the same weight. -/
def unrollRing {w T : ℕ} (hw : 2 ≤ w) (hT : w - 1 ≤ T)
    (h : M.RingLogical w (by omega)) (i0 : Fin w) (hempty : h.hist i0 = 0) :
    M.OpenLogical T (by omega) where
  hist := fun r =>
    if r.val < w - 1 then
      h.hist ⟨(i0.val + 1 + r.val) % w, Nat.mod_lt _ (by omega)⟩
    else 0
  start_zero := by
    have h0lt : 0 < w - 1 := by omega
    simp only [h0lt, ↓reduceIte, add_zero]
    have hring := h.ring_zero ⟨(i0.val + 1) % w, Nat.mod_lt _ (by omega)⟩
    have hprev : ((i0.val + 1) % w + w - 1) % w = i0.val := by
      have hi : i0.val < w := i0.2
      have h1 : ((i0.val + 1) % w + (w - 1)) % w = (i0.val + 1 + (w - 1)) % w := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : (i0.val + 1) % w + w - 1 = (i0.val + 1) % w + (w - 1) := by omega
      have h3 : i0.val + 1 + (w - 1) = i0.val + w := by omega
      rw [h2, h1, h3, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hidx : (⟨((i0.val + 1) % w + w - 1) % w, Nat.mod_lt _ (by omega)⟩ : Fin w) = i0 :=
      Fin.ext hprev
    rw [hidx, hempty, M.t_zero, add_zero] at hring
    exact hring
  step_zero := by
    intro r hr0 hrT
    by_cases hlt : r < w - 1
    · have hlt' : r - 1 < w - 1 := by omega
      simp only [hlt, hlt', ↓reduceIte]
      have hring := h.ring_zero ⟨(i0.val + 1 + r) % w, Nat.mod_lt _ (by omega)⟩
      have hprev : ((i0.val + 1 + r) % w + w - 1) % w = (i0.val + 1 + (r - 1)) % w := by
        have h1 : ((i0.val + 1 + r) % w + (w - 1)) % w = (i0.val + 1 + r + (w - 1)) % w := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : (i0.val + 1 + r) % w + w - 1 = (i0.val + 1 + r) % w + (w - 1) := by omega
        have h3 : i0.val + 1 + r + (w - 1) = i0.val + 1 + (r - 1) + w := by omega
        rw [h2, h1, h3, Nat.add_mod_right]
      convert hring using 2
      exact congrArg M.t (congrArg h.hist (Fin.ext hprev.symm))
    · by_cases heq : r = w - 1
      · have hlt' : r - 1 < w - 1 := by omega
        simp only [hlt, hlt', ↓reduceIte, map_zero, zero_add]
        have hring := h.ring_zero i0
        rw [hempty, map_zero, zero_add] at hring
        have hprev : (i0.val + w - 1) % w = (i0.val + 1 + (r - 1)) % w := by
          have : i0.val + 1 + (r - 1) = i0.val + w - 1 := by omega
          rw [this]
        convert hring using 1
        exact congrArg M.t (congrArg h.hist (Fin.ext hprev.symm))
      · have hge' : ¬ (r - 1 < w - 1) := by omega
        simp [hlt, hge', M.t_zero]
  end_zero := by
    by_cases hTgt : T - 1 < w - 1
    · have heq : T - 1 = w - 2 := by omega
      simp only [hTgt, ↓reduceIte]
      have hring := h.ring_zero i0
      rw [hempty, map_zero, zero_add] at hring
      have hprev : (i0.val + 1 + (T - 1)) % w = (i0.val + w - 1) % w := by
        have : i0.val + 1 + (T - 1) = i0.val + w - 1 := by omega
        rw [this]
      convert hring using 1
      exact congrArg M.t (congrArg h.hist (Fin.ext hprev))
    · simp [hTgt, M.t_zero]
  log_nz := by
    -- Bijection between `{r : Fin T | r < w - 1}` and `{i : Fin w | i ≠ i0}`
    have hlogEq :
        M.histLog (fun r : Fin T =>
          if r.val < w - 1 then
            h.hist ⟨(i0.val + 1 + r.val) % w, Nat.mod_lt _ (by omega)⟩
          else 0) = M.histLog h.hist := by
      classical
      unfold histLog
      have hdrop : ∑ i : Fin w, M.L *ᵥ M.g (h.hist i) =
          ∑ i ∈ Finset.univ.erase i0, M.L *ᵥ M.g (h.hist i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hempty, map_zero,
            Matrix.mulVec_zero, zero_add]
      rw [hdrop]
      have hfilt : ∑ r : Fin T,
            M.L *ᵥ M.g (if r.val < w - 1 then
              h.hist ⟨(i0.val + 1 + r.val) % w, Nat.mod_lt _ (by omega)⟩ else 0) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin T => r.val < w - 1),
            M.L *ᵥ M.g (h.hist ⟨(i0.val + 1 + r.val) % w, Nat.mod_lt _ (by omega)⟩) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin T => r.val < w - 1)]
        have h2 : ∑ r ∈ Finset.univ.filter (fun r : Fin T => ¬ r.val < w - 1),
            M.L *ᵥ M.g (if r.val < w - 1 then
              h.hist ⟨(i0.val + 1 + r.val) % w, Nat.mod_lt _ (by omega)⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero (fun r hr => ?_)
          have hnot := (Finset.mem_filter.mp hr).2
          simp [hnot]
        rw [h2, add_zero]
        refine Finset.sum_congr rfl (fun r hr => ?_)
        simp [(Finset.mem_filter.mp hr).2]
      rw [hfilt]
      refine Finset.sum_bij
        (fun r _ => (⟨(i0.val + 1 + r.val) % w, Nat.mod_lt _ (by omega)⟩ : Fin w))
        (fun r hr => by
          have hrlt : r.val < w - 1 := (Finset.mem_filter.mp hr).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro heq
          have hv : (i0.val + 1 + r.val) % w = i0.val := congrArg Fin.val heq
          have hi : i0.val < w := i0.2
          have : (1 + r.val) % w = 0 := by
            by_cases hsum : i0.val + 1 + r.val < w
            · rw [Nat.mod_eq_of_lt hsum] at hv; omega
            · have hsum2 : i0.val + 1 + r.val - w < w := by omega
              have hmod : (i0.val + 1 + r.val) % w = i0.val + 1 + r.val - w := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsum2]
              rw [hmod] at hv; omega
          rw [Nat.mod_eq_of_lt (by omega)] at this
          omega)
        (fun r1 hr1 r2 hr2 heq => by
          have h1 : r1.val < w - 1 := (Finset.mem_filter.mp hr1).2
          have h2 : r2.val < w - 1 := (Finset.mem_filter.mp hr2).2
          have hv : (i0.val + 1 + r1.val) % w = (i0.val + 1 + r2.val) % w :=
            congrArg Fin.val heq
          have hi : i0.val < w := i0.2
          have hsub : ∀ x < w - 1, (i0.val + 1 + x) % w =
              if i0.val + 1 + x < w then i0.val + 1 + x else i0.val + 1 + x - w := by
            intro x hx
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub r1.val h1, hsub r2.val h2] at hv
          split_ifs at hv <;> exact Fin.ext (by omega))
        (fun i hi => by
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          have hne' : i.val ≠ i0.val := fun h => hne (Fin.ext h)
          let rval := if i0.val < i.val then i.val - i0.val - 1 else i.val + w - i0.val - 1
          have hrlt : rval < w - 1 := by
            dsimp only [rval]; split_ifs <;> omega
          refine ⟨⟨rval, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrlt⟩, Fin.ext ?_⟩
          dsimp only [rval]
          split_ifs with hlt
          · have hEq : i0.val + 1 + (i.val - i0.val - 1) = i.val := by omega
            rw [hEq, Nat.mod_eq_of_lt i.2]
          · have hEq : i0.val + 1 + (i.val + w - i0.val - 1) = i.val + w := by omega
            rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
        (fun _ _ => rfl)
    rw [hlogEq]
    exact h.log_nz

theorem unrollRing_wt_eq {w T : ℕ} (hw : 2 ≤ w) (hT : w - 1 ≤ T)
    (h : M.RingLogical w (by omega)) (i0 : Fin w) (hempty : h.hist i0 = 0) :
    M.histWt (M.unrollRing hw hT h i0 hempty).hist = M.histWt h.hist := by
  classical
  unfold histWt unrollRing
  dsimp only
  have hdrop : ∑ i : Fin w, M.wt (h.hist i) =
      ∑ i ∈ Finset.univ.erase i0, M.wt (h.hist i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hempty, M.wt_zero, zero_add]
  rw [hdrop]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin T => r.val < w - 1)]
  have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin T => ¬ r.val < w - 1),
      M.wt (if r.val < w - 1 then
        h.hist ⟨(i0.val + 1 + r.val) % w, Nat.mod_lt _ (by omega)⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    simp [(Finset.mem_filter.mp hr).2, M.wt_zero]
  rw [hzero, add_zero]
  have hfilt : ∑ r ∈ Finset.univ.filter (fun r : Fin T => r.val < w - 1),
        M.wt (if r.val < w - 1 then
          h.hist ⟨(i0.val + 1 + r.val) % w, Nat.mod_lt _ (by omega)⟩ else 0) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin T => r.val < w - 1),
        M.wt (h.hist ⟨(i0.val + 1 + r.val) % w, Nat.mod_lt _ (by omega)⟩) := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    simp [(Finset.mem_filter.mp hr).2]
  rw [hfilt]
  refine Finset.sum_bij
    (fun r _ => (⟨(i0.val + 1 + r.val) % w, Nat.mod_lt _ (by omega)⟩ : Fin w))
    (fun r hr => by
      have hrlt : r.val < w - 1 := (Finset.mem_filter.mp hr).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hv : (i0.val + 1 + r.val) % w = i0.val := congrArg Fin.val heq
      have hi : i0.val < w := i0.2
      by_cases hsum : i0.val + 1 + r.val < w
      · rw [Nat.mod_eq_of_lt hsum] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega)
    (fun r1 hr1 r2 hr2 heq => by
      have h1 : r1.val < w - 1 := (Finset.mem_filter.mp hr1).2
      have h2 : r2.val < w - 1 := (Finset.mem_filter.mp hr2).2
      have hv : (i0.val + 1 + r1.val) % w = (i0.val + 1 + r2.val) % w := congrArg Fin.val heq
      have hi : i0.val < w := i0.2
      have hsub : ∀ x < w - 1, (i0.val + 1 + x) % w =
          if i0.val + 1 + x < w then i0.val + 1 + x else i0.val + 1 + x - w := by
        intro x hx
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub r1.val h1, hsub r2.val h2] at hv
      split_ifs at hv <;> exact Fin.ext (by omega))
    (fun i hi => by
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      have hne' : i.val ≠ i0.val := fun h => hne (Fin.ext h)
      let rval := if i0.val < i.val then i.val - i0.val - 1 else i.val + w - i0.val - 1
      have hrlt : rval < w - 1 := by dsimp only [rval]; split_ifs <;> omega
      refine ⟨⟨rval, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrlt⟩, Fin.ext ?_⟩
      dsimp only [rval]
      split_ifs with hlt
      · have hEq : i0.val + 1 + (i.val - i0.val - 1) = i.val := by omega
        rw [hEq, Nat.mod_eq_of_lt i.2]
      · have hEq : i0.val + 1 + (i.val + w - i0.val - 1) = i.val + w := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
    (fun _ _ => rfl)

/-- **Theorem `thm:ring-threshold`, finite-horizon equivalence (`w ≥ 2`, `T ≥ w - 1`)**:
 `D_B(o, T) ≥ w ↔ d_ring(o, w) ≥ w`. -/
theorem ring_threshold_finite_iff {w T : ℕ} (hw : 2 ≤ w) (hT : w - 1 ≤ T) :
    M.OpenDistGt T (by omega) (w - 1) ↔ M.RingDistGt w (by omega) (w - 1) := by
  constructor
  · intro hopen hring
    by_contra hle
    have hlt : M.histWt hring.hist < w := by omega
    obtain ⟨i0, hempty⟩ := M.exists_empty_round hring.hist hlt
    have hopenW := hopen (M.unrollRing hw hT hring i0 hempty)
    rw [M.unrollRing_wt_eq hw hT hring i0 hempty] at hopenW
    omega
  · exact M.ring_lower_bound (by omega) (by omega) (w - 1)

/-- **Theorem `thm:ring-threshold`, Eq. `eq:ring-threshold` (all-rounds equivalence)**:
 For every `w ≥ 1`, `d_∞ ≥ w ↔ d_ring(w) ≥ w`. -/
theorem ring_threshold_iff {w : ℕ} (hw : 1 ≤ w) :
    (∀ (T : ℕ) (hT : 0 < T), M.OpenDistGt T hT (w - 1)) ↔ M.RingDistGt w hw (w - 1) := by
  constructor
  · intro hall
    by_cases hw1 : w = 1
    · subst hw1
      intro hring
      -- A logical has nonzero logical signature, hence cannot be identically 0, so weight > 0
      by_contra hle
      have hwt0 : M.histWt hring.hist = 0 := by omega
      have hall0 : ∀ i : Fin 1, hring.hist i = 0 := by
        intro i
        have hi0 : M.wt (hring.hist i) = 0 := by
          unfold histWt at hwt0
          exact Finset.sum_eq_zero_iff.mp hwt0 i (Finset.mem_univ i)
        exact M.eq_zero_of_wt_zero _ hi0
      apply hring.log_nz
      unfold histLog
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [hall0 i, map_zero, Matrix.mulVec_zero]
    · have hw2 : 2 ≤ w := by omega
      exact (M.ring_threshold_finite_iff hw2 (le_refl (w - 1))).mp (hall (w - 1) (by omega))
  · intro hring T hT
    exact M.ring_lower_bound hT hw (w - 1) hring

#print axioms ring_lower_bound
#print axioms ring_threshold_finite_iff
#print axioms ring_threshold_iff

end RoundModel
end FFDistProofs.RingReduction
