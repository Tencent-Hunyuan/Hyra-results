/- Non-vacuity toys for T3, T1, T2 (all checked by `decide`, no native_decide). -/
import TwoLevel.S0
import TwoLevel.Proj
import TwoLevel.StrongMin

open Matrix

namespace CDCert.TwoLevel.Toy
open CDCert CDCert.TwoLevel

/-! ### T3: a slack-0 refutation whose hypotheses all hold.
Columns: c0 = {d0,d1}, c1 = {d0,d2}, c2 = {d0,d1,d2}; sel = {c0} (odd at d0, d1); avail = {c1, c2}; packing [d0]
(domain {c1, c2}). Step (d1, 0) keeps the columns covering d1 (target 1): {c2}; step (d2, 0) keeps those NOT
covering d2 (target 0): {} — wipe-out. -/
abbrev E3 : Mat := { m := 3, k := 1, n := 3, H := !![1, 1, 1; 1, 0, 1; 0, 1, 1], L := !![0, 0, 0] }
abbrev sel3 : Finset (Fin 3) := {0}
abbrev avail3 : Finset (Fin 3) := {1, 2}
abbrev steps3 : List (Fin E3.m × ℕ) := [((1 : Fin 3), 0), ((2 : Fin 3), 0)]

theorem t3_hyps :
    Disjoint sel3 avail3 ∧ [0].Nodup ∧ (∀ d ∈ [0], E3.odd sel3 d) ∧
    [0].Pairwise (fun d d' => ∀ c, c ∈ E3.nbrs avail3 d → c ∉ E3.nbrs avail3 d') ∧
    derivWipe E3 sel3 avail3 [0] steps3 (0 : Fin 3) = true := by
  refine ⟨by decide, by decide, ?_, by simp, by decide⟩
  intro d hd
  simp only [List.mem_singleton] at hd
  subst hd
  exact ⟨by decide, by decide⟩

/-- T3 applied: the toy's hypotheses hold, so no completion of size ≤ 1 exists. -/
theorem t3_conclusion : NoCompletion E3 sel3 avail3 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := t3_hyps
  exact stmt_s0Sound E3 sel3 avail3 [0] steps3 0 h1 h2 h3 h4 h5

/-- Malformed derivations are rejected: an out-of-range variable index, and a step at which another variable is
not fixed (two domains {c1,c2}: at d1, c1 does not cover and c2 does). -/
theorem t3_malformed :
    derivWipe E3 sel3 avail3 [0] [((1 : Fin 3), 5)] (0 : Fin 3) = false ∧
    derivWipe E3 sel3 avail3 [0, 0] [((1 : Fin 3), 0)] (0 : Fin 3) = false := by
  constructor <;> decide

/-- A satisfiable instance is not refuted: with sel = ∅ (no odd detector) and no packed detector, the empty
completion closes the syndrome, and the terminal check at d0 fails, so derivWipe is false. -/
theorem t3_feasible_rejected : derivWipe E3 ∅ avail3 [] [] (0 : Fin 3) = false := by decide

/-! ### T1: identity class map on H = [1 1], L = [1 0]; e = {0, 1} is a logical. -/
abbrev E1 : Mat := { m := 1, k := 1, n := 2, H := !![1, 1], L := !![1, 0] }
abbrev κ1 : ClassMap E1 E1 := ⟨fun c => some c⟩

theorem t1_hyps : κ1.SpanOK ∧ κ1.LogOK rfl ∧ E1.IsLogical (ind ({0, 1} : Finset (Fin 2))) := by
  refine ⟨⟨1, ?_⟩, ?_, ?_⟩
  · intro c; funext i; fin_cases c <;> fin_cases i <;> rfl
  · intro c j; fin_cases c <;> fin_cases j <;> rfl
  · constructor
    · funext i; fin_cases i; decide
    · intro h; have := congrFun h 0; revert this; decide

theorem t1_conclusion : E1.IsLogical (ind (κ1.proj {0, 1})) ∧ (κ1.proj {0, 1}).card ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := t1_hyps
  exact stmt_projection E1 E1 κ1 rfl h1 h2 {0, 1} h3

/-! ### T2: x = {0,1,2} on H = [1 1 0], L = [1 0 0] is a logical but not strongly minimal ({2} is closed);
y = {0,1} is strongly minimal. -/
abbrev E2 : Mat := { m := 1, k := 1, n := 3, H := !![1, 1, 0], L := !![1, 0, 0] }

theorem t2_x_logical : E2.IsLogical (ind ({0, 1, 2} : Finset (Fin 3))) := by
  constructor
  · funext i; fin_cases i; decide
  · intro h; have := congrFun h 0; revert this; decide

theorem t2_x_not_sm : ¬ StronglyMinimal E2 {0, 1, 2} := by
  intro h
  apply h.2 {2} (by decide) (by decide) (by decide)
  funext i; fin_cases i; decide

theorem t2_conclusion : ∃ y ⊆ ({0, 1, 2} : Finset (Fin 3)), StronglyMinimal E2 y :=
  stmt_strongMinExists E2 _ t2_x_logical

end CDCert.TwoLevel.Toy
