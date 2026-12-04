import Formal.RegisterProgram
import Mathlib.Tactic

namespace HYM072
namespace StackProgram

private theorem extend_read (a : Allocation K L) (s : Memory K V) (frame) (k : K) :
    (a.extend s frame).tapes (a.slot k) = s.tapes k := by
  simp [Allocation.extend,(a.lookup (a.slot k) k).mpr rfl]

private theorem extend_update [DecidableEq K] [DecidableEq L] (a : Allocation K L)
    (ts : K → List Bool) (frame : L → List Bool) (k : K) (value : List Bool) :
    Function.update (fun j => (a.source j).elim (frame j) ts) (a.slot k) value =
    fun j => (a.source j).elim (frame j) (Function.update ts k value) := by
  funext j
  by_cases h : a.slot k = j
  · subst j; simp [(a.lookup _ k).mpr rfl]
  · rw [Function.update_of_ne (Ne.symm h)]
    cases e : a.source j with
    | none => rfl
    | some i =>
      have hi : i ≠ k := by rintro rfl; exact h ((a.lookup j i).mp e)
      simp [hi]

private theorem allocate_op [DecidableEq K] [DecidableEq L] (a : Allocation K L) (op : Op K V)
    (s : Memory K V) (frame) :
    (op.allocate a).exec (a.extend s frame) = a.extend (op.exec s) frame := by
  cases op <;> simp [Op.allocate,Op.exec,extend_read,Allocation.extend,extend_update,
    fun k => (a.lookup (a.slot k) k).mpr rfl]

theorem register_allocation_execution [DecidableEq K] [DecidableEq L] (a : Allocation K L)
    (frame : L → List Bool) {p : Program K V} {s t : Memory K V} {n : ℕ}
    (h : Executes p s n t) :
    Executes (p.allocate a) (a.extend s frame) n (a.extend t frame) := by
  induction h with
  | step op s => rw [← allocate_op]; exact .step .. 
  | seq _ _ ih jh => exact .seq ih jh
  | yes h _ ih => exact .yes h ih
  | no h _ ih => exact .no h ih
  | stop h => exact .stop h
  | again h _ _ ih jh => exact .again h ih jh

theorem register_allocation_bound [DecidableEq K] [DecidableEq L] (a : Allocation K L)
    (frame : L → List Bool) {p : Program K V} {s t : Memory K V} {n : ℕ}
    (h : Within p s n t) :
    Within (p.allocate a) (a.extend s frame) n (a.extend t frame) := by
  obtain ⟨m,le,run⟩ := h
  exact ⟨m,le,register_allocation_execution a frame run⟩

end StackProgram
end HYM072
