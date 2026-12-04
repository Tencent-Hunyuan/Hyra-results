import Formal.Precheck
import Formal.Proof.Wire
import Mathlib.Tactic
namespace HYM072
open Encoding

theorem occurrence_check_iff (z : OccWire) : occurrenceCheck z = true ↔ legalOcc z := by
  simp [occurrenceCheck,legalOcc,validLinear,validPair,and_assoc]

theorem occurrence_precheck_iff (P : ℕ → ℚ) (w : Bits) (z : OccWire) :
    checkedOccurrence P w = some z ↔ occField.decode w = some z ∧ legalOcc z ∧
      1 ≤ (z.2.2.2.2.value-z.2.2.2.1.value)*P w.length := by
  cases read : occField.decode w with
  | none => simp [checkedOccurrence,read]
  | some a =>
    simp only [checkedOccurrence,read,bind,pure,Option.bind_some,Bool.and_eq_true,occurrence_check_iff,
      decide_eq_true_eq,Option.some.injEq]
    split_ifs with test
    all_goals simp only [Bool.and_eq_true,decide_eq_true_eq,occurrence_check_iff] at test
    all_goals by_cases he : a=z <;> simp_all

theorem occurrence_guard_preserves (P : ℕ → ℚ) (simulate : OccWire → GraphWire)
    (w : Bits) (z : OccWire) (read : occField.decode w = some z) (legal : legalOcc z)
    (hp : 0<P w.length) (gap : 1/P w.length ≤ z.2.2.2.2.value-z.2.2.2.1.value) :
    guardOccurrenceReduction P simulate w = graphField.write (simulate z) ∧
      ⌈1/(z.2.2.2.2.value-z.2.2.2.1.value)⌉₊ ≤ ⌈P w.length⌉₊ := by
  have prod := (div_le_iff₀ hp).mp gap
  have pass := (occurrence_precheck_iff P w z).mpr ⟨read,legal,prod⟩
  have positive := (one_div_pos.mpr hp).trans_le gap
  exact ⟨by simp [guardOccurrenceReduction,pass],Nat.ceil_mono ((div_le_iff₀ positive).mpr (by linarith only [prod]))⟩

theorem occurrence_guard_fallback (P : ℕ → ℚ) (simulate : OccWire → GraphWire) (w : Bits)
    (reject : checkedOccurrence P w = none) : guardOccurrenceReduction P simulate w =
      graphField.write (2,[],fractionOf 0,fractionOf 1) := by
  simp [guardOccurrenceReduction,reject]
end HYM072
