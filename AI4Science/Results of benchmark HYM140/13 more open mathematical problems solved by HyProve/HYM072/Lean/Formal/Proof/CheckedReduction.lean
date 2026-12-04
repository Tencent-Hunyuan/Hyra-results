import Formal.CheckedReduction
import Formal.Proof.OccurrenceDecision
import Formal.Proof.ParserTag
import Formal.Proof.GuardedMachine
import Formal.Proof.PromiseKarp
import Formal.Proof.Precheck
import Formal.Proof.PromisePolynomial
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace PromiseKarp
open Encoding Polynomial Turing ParserStage

theorem guarded_stage_reduction (F : Cursor → Option Cursor) (a : Stage F) (f : Bits → Bits)
    (fallback : Bits) (time : Bits → ℕ) (bound : Polynomial ℕ)
    (sim : Simulator (fun w => (F (initial w)).isSome=true) f time)
    (promised : ∀ w,(F (initial w)).isSome=true → time w≤bound.eval w.length) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : Bits => if (F (initial w)).isSome then f w else fallback)) := by
  obtain ⟨tag⟩ := tagged_stage_machine F a
  obtain ⟨g,⟨clocked⟩,same⟩ := cutoff_on_promised_words _ f time sim bound promised
  obtain ⟨guard⟩ := GuardedMachine.guarded_bit_machine g clocked fallback
  have full := SequenceMachine.polynomial_time_composition id id id false _ _ tag guard
  have eq : (GuardedMachine.choose g fallback ∘ (fun w : Bits => (F (initial w)).isSome::w))=
      (fun w => if (F (initial w)).isSome then f w else fallback) := by
    funext w
    cases e : (F (initial w)).isSome <;> simp [GuardedMachine.choose,e,Function.comp_def,same]
  rwa [eq] at full

/-- The occurrence precheck runs before the promised raw simulator. Rejection returns the paper's fixed graph. -/
theorem occurrence_guard_polynomial (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q)
    (simulate : OccWire → GraphWire) (D : Polynomial ℕ)
    (sim : Simulator (fun w => (sourceData Q w).isSome=true)
      (guardOccurrenceReduction (fun n => Q.eval (n:ℚ)) simulate)
      (fun w => D.eval (w.length+⌈1/simulatedGap Q w⌉₊))) :
    Nonempty (TM2ComputableInPolyTime id id (guardOccurrenceReduction (fun n => Q.eval (n:ℚ)) simulate)) := by
  let F := occurrencePipeline Q
  let f := guardOccurrenceReduction (fun n => Q.eval (n:ℚ)) simulate
  let fall := graphField.write (2,[],fractionOf 0,fractionOf 1)
  let cost := fun w : Bits => D.eval (w.length+⌈1/simulatedGap Q w⌉₊)
  obtain ⟨a⟩ := occurrence_precheck_stage Q coeff
  have chk (w : Bits) : (F (initial w)).isSome=(sourceData Q w).isSome := precheck_equal Q coeff w
  have S : Simulator (fun w => (F (initial w)).isSome=true) f cost :=
    { sim with runs := fun w h => sim.runs w ((chk w) ▸ h) }
  let P := D.comp (X+naturalMajorant Q)
  have upper (w : Bits) (h : (F (initial w)).isSome=true) : cost w≤P.eval w.length := by
    rw [chk] at h
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
    have info := (occurrence_precheck_iff _ w z).mp hz
    let g := z.2.2.2.2.value-z.2.2.2.1.value
    have pos : 0<g := sub_pos.mpr info.2.1.2.2
    have inverse : 1/g≤Q.eval (w.length:ℚ) := (div_le_iff₀ pos).mpr (by simpa [g,mul_comm] using info.2.2)
    have ceil := Nat.ceil_le.mpr (inverse.trans (natural_majorant_bound Q w.length))
    have gapEq : simulatedGap Q w=g := by simp [simulatedGap,hz,g]
    simpa [cost,P,gapEq,eval_comp,eval_add] using nat_poly_mono D (Nat.add_le_add_left ceil w.length)
  have total := guarded_stage_reduction F a f fall cost P S upper
  have eq : (fun w => if (F (initial w)).isSome then f w else fall)=f := by
    funext w; rw [chk]; cases h : sourceData Q w with
    | none =>
      change fall=f w
      exact (occurrence_guard_fallback _ _ _ h).symm
    | some z => rfl
  rwa [eq] at total

end PromiseKarp
end HYM072
