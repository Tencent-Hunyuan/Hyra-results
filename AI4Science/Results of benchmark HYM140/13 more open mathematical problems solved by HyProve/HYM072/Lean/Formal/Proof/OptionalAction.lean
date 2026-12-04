import Formal.OptionalAction
import Formal.Proof.ActionCost
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.RegisterAction
open BitArithmetic Polynomial
private theorem optional_bound (b : Bool) (P : Polynomial ℕ) (B : ℕ) :
    8*1+4+(b.toNat+1)*(P.eval B+16*1+20)≤(optionalCost P).eval B := by
  cases b <;> simp only [optionalCost,eval_ofNat,eval_add,eval_mul,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem optional_action [DecidableEq I] (a : Action I) (c : I) (s u : Store I) (b : Bool) (P : Polynomial ℕ) (B : ℕ)
    (flag : s c=[b]) (run : Runs a (Function.update s c []) u (P.eval B)) :
    Runs (a.counted c) s (if b then u else Function.update s c []) ((optionalCost P).eval B) := by
  let t := Function.update s c []
  let states := fun j : ℕ => if j=0 then t else u
  have count : value (s c)=b.toNat := by rw [flag]; cases b <;> rfl
  have each (j : ℕ) (h : j<value (s c)) : Runs a (states j) (states (j+1)) (P.eval B) := by
    rw [count] at h
    cases b with
    | false => exact (Nat.not_lt_zero j h).elim
    | true => have eq : j=0 := by change j<1 at h; omega
              subst j; exact run
  have hrun := run_counted c a s states (P.eval B) (by rfl) each
  have eq : states (value (s c))=(if b then u else t) := by rw [count]; cases b <;> rfl
  have len : (s c).length=1 := by rw [flag]; rfl
  rw [eq] at hrun
  obtain ⟨j,cost,r⟩ := hrun
  rw [count,len] at cost
  exact ⟨j,cost.trans (optional_bound b P B),r⟩
end HYM072.RegisterAction
