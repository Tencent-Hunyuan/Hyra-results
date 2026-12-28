import V3NativeDualBytes
import Mathlib.Tactic

namespace CDCert.V3.Native

/-- Successful decoding returns exactly the requested number of rows and a
 monotone byte position within the supplied buffer. -/
theorem parseDualRows_spec (data : ByteArray) (width count pos : Nat)
    (rows : List DualRow) (final : Nat)
    (h : parseDualRows data width count pos = some (rows, final)) :
    rows.length = count ∧ pos ≤ final ∧ final ≤ data.size := by
  induction count generalizing pos rows final with
  | zero =>
    rw [parseDualRows] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨rfl, le_refl _, hc.2⟩
    · contradiction
  | succ count ih =>
    rw [parseDualRows] at h
    split at h
    · dsimp only at h
      split at h
      · split at h
        · contradiction
        · rename_i rs stop hparse
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hlen, hlo, hhi⟩ := ih _ rs stop hparse
          exact ⟨by simp [hlen], by omega, hhi⟩
      · contradiction
    · contradiction

#print axioms parseDualRows_spec

end CDCert.V3.Native
