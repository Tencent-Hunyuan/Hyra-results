import Formal.PromiseKarp
import Formal.Proof.SequenceMachine
import Formal.Proof.AffineResources
import Mathlib.Tactic
namespace HYM072
namespace PromiseKarp
open Turing Polynomial

theorem polynomial_clock_bound (p : Polynomial ℕ) : ∃ C d : ℕ, ∀ n : ℕ, p.eval n≤C*(n+1)^d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,i,ha⟩ := hp; obtain ⟨b,j,hb⟩ := hq
    use a+b,max i j
    intro n
    rw [eval_add,add_mul]
    exact add_le_add ((ha n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..))))
      ((hb n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..))))
  | monomial d a => exact ⟨a,d,fun n => by simp only [eval_monomial]; gcongr; omega⟩

theorem cutoff_on_promised_words (P : Bits → Prop) (f : Bits → Bits) (time : Bits → ℕ)
    (sim : Simulator P f time) (D : Polynomial ℕ) (bound : ∀ w, P w → time w≤D.eval w.length) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,P w → g w=f w := by
  obtain ⟨C,d,hD⟩ := polynomial_clock_bound D
  let a := sim.inputAlphabet
  let b := sim.outputAlphabet
  let actual (u : List (sim.tm.Γ sim.tm.k₀)) := (f (u.map a)).map b.symm
  let ok (u : List (sim.tm.Γ sim.tm.k₀)) := P (u.map a)
  have timed (u) (h : ok u) : TM2OutputsInTime sim.tm u (some (actual u)) (C*(u.length+1)^d) := by
    have run := sim.runs (u.map a) h
    change TM2OutputsInTime sim.tm ((u.map a).map a.symm) (some (actual u)) _ at run
    simpa only [List.map_map,Equiv.symm_comp_self,List.map_id_fun,id_eq] using
      (show TM2OutputsInTime sim.tm ((u.map a).map a.symm) (some (actual u)) (C*(u.length+1)^d) from
        ⟨⟨run.steps,run.evals_in_steps⟩,run.steps_le_m.trans ((bound _ h).trans (by simpa using hD u.length))⟩)
  obtain ⟨g,⟨M⟩,agree⟩ := MachineCleanup.totalize_promise_machine sim.tm (a.symm false) C d [] ok actual timed
  let result (w : Bits) := (g (w.map a.symm)).map b
  refine ⟨result,⟨{ tm := M.tm
                    inputAlphabet := M.inputAlphabet.trans a
                    outputAlphabet := M.outputAlphabet.trans b
                    time := M.time
                    outputsFun := ?_ }⟩,?_⟩
  · intro w; have r := M.outputsFun (w.map a.symm)
    simpa [result,List.map_map,Function.comp_def] using r
  · intro w hw
    have eq : (w.map a.symm).map a=w := by simp
    have h : ok (w.map a.symm) := by simpa [ok,eq] using hw
    simp [result,agree _ h,actual,eq]

/-- Each stage is cut off using its promise bound, even for undecidable raw syntax. -/
theorem fixed_chain_cutoff (valid : ℕ → Bits → Prop) (f : ℕ → Bits → Bits)
    (time : ℕ → Bits → ℕ) (D : ℕ → Polynomial ℕ)
    (k : ℕ) (sim : ∀ i, i<k → Simulator (valid i) (f i) (time i))
    (bound : ∀ i, i<k → ∀ w, valid i w → time i w≤(D i).eval w.length)
    (next : ∀ i, i<k → ∀ w, valid i w → valid (i+1) (f i w)) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧
      ∀ w, valid 0 w → valid k (g w) ∧ g w=chain f k w := by
  induction k with
  | zero => exact ⟨id,⟨idComputableInPolyTime id⟩,fun _ h => ⟨h,rfl⟩⟩
  | succ i ih =>
    obtain ⟨g,⟨A⟩,hg⟩ := ih (fun j hj => sim j (by omega)) (fun j hj => bound j (by omega)) (fun j hj => next j (by omega))
    obtain ⟨h,⟨B⟩,agree⟩ := cutoff_on_promised_words _ _ _ (sim i (by omega)) _ (bound i (by omega))
    refine ⟨h ∘ g,SequenceMachine.polynomial_time_composition id id id false g h A B,?_⟩
    intro w hw
    obtain ⟨ok,eq⟩ := hg w hw
    change valid (i+1) (h (g w)) ∧ h (g w)=f i (chain f i w)
    rw [agree _ ok]
    exact ⟨next i (by omega) _ ok,congrArg (f i) eq⟩

end PromiseKarp
end HYM072
