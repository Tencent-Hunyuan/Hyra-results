/-
Code/ExecQS0.lean — proofs of QS0a–c (decoder locality) for the streaming checker (streaming mode; statements
in Code/ExecQSSpec.lean).
Each frozen decoder (TwoLevel/ExecCore.lean 8311e8b3: rdvAux / rdv / rdvs / rdList / rdPairs) reads exactly the bytes
[p1, q1) of its array, and the result depends only on their values: the same bytes at p2 of another array give the
same value, at p2 + (q1 - p1).
-/
import Code.ExecQSSpec

namespace CDCert
namespace Code
namespace Exec
open CDCert.TwoLevel.Exec CDCert.Fast

/-! ### SameBytes: restriction and shift -/

theorem sameBytes_restrict {d1 d2 : ByteArray} {p1 q1 p2 q : Nat} (h : SameBytes d1 p1 q1 d2 p2) (hq : q ≤ q1) :
    SameBytes d1 p1 q d2 p2 :=
  fun j hj => h j (by omega)

theorem sameBytes_shift {d1 d2 : ByteArray} {p1 q1 p2 m : Nat} (h : SameBytes d1 p1 q1 d2 p2) (h1 : p1 ≤ m) :
    SameBytes d1 m q1 d2 (p2 + (m - p1)) := by
  intro j hj
  have := h (m - p1 + j) (by omega)
  refine ⟨by omega, by omega, ?_⟩
  have e1 : p2 + (m - p1) + j = p2 + (m - p1 + j) := by omega
  have e2 : m + j = p1 + (m - p1 + j) := by omega
  rw [e1, e2]; exact this.2.2

/-! ### rdvAux / rdv -/

theorem rdvAux_local (d1 : ByteArray) : ∀ (f p1 acc pw v q1 : Nat), rdvAux d1 f p1 acc pw = some (v, q1) →
    p1 < q1 ∧ q1 ≤ d1.size ∧
    ∀ (d2 : ByteArray) (p2 : Nat), SameBytes d1 p1 q1 d2 p2 → rdvAux d2 f p2 acc pw = some (v, p2 + (q1 - p1)) := by
  intro f
  induction f with
  | zero => intro p1 acc pw v q1 h; simp [rdvAux] at h
  | succ f ih =>
    intro p1 acc pw v q1 h
    unfold rdvAux at h
    by_cases hp : p1 < d1.size
    · rw [if_pos hp] at h
      by_cases hx : (d1.get! p1).toNat < 128
      · rw [if_pos hx] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨by omega, by omega, fun d2 p2 hs => ?_⟩
        obtain ⟨-, hp2, hb⟩ := hs 0 (by omega)
        simp only [Nat.add_zero] at hp2 hb
        unfold rdvAux
        rw [if_pos hp2, hb, if_pos hx]
        congr 2; omega
      · rw [if_neg hx] at h
        obtain ⟨h1, h2, h3⟩ := ih (p1 + 1) _ _ v q1 h
        refine ⟨by omega, h2, fun d2 p2 hs => ?_⟩
        obtain ⟨-, hp2, hb⟩ := hs 0 (by omega)
        simp only [Nat.add_zero] at hp2 hb
        have hs' : SameBytes d1 (p1 + 1) q1 d2 (p2 + 1) := by
          have := sameBytes_shift hs (show p1 ≤ p1 + 1 by omega)
          simpa [show p1 + 1 - p1 = 1 by omega] using this
        unfold rdvAux
        rw [if_pos hp2, hb, if_neg hx, h3 d2 (p2 + 1) hs']
        congr 2; omega
    · rw [if_neg hp] at h; exact absurd h (by simp)

theorem rdv_local : Stmt_rdvLocal := by
  intro d1 p1 v q1 h
  exact rdvAux_local d1 10 p1 0 1 v q1 h

/-! ### rdvs / rdList -/

theorem rdvs_local (d1 : ByteArray) : ∀ (k p1 : Nat) (v : List Nat) (q1 : Nat), p1 ≤ d1.size →
    rdvs d1 k p1 = some (v, q1) →
    p1 ≤ q1 ∧ q1 ≤ d1.size ∧
    ∀ (d2 : ByteArray) (p2 : Nat), SameBytes d1 p1 q1 d2 p2 → rdvs d2 k p2 = some (v, p2 + (q1 - p1)) := by
  intro k
  induction k with
  | zero =>
    intro p1 v q1 hp h
    simp only [rdvs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, hp, fun d2 p2 _ => by simp [rdvs]⟩
  | succ k ih =>
    intro p1 v q1 hp h
    simp only [rdvs] at h
    split at h
    · exact absurd h (by simp)
    · rename_i x q hx
      split at h
      · exact absurd h (by simp)
      · rename_i xs r hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨a1, a2, a3⟩ := rdv_local d1 p1 x q hx
        obtain ⟨b1, b2, b3⟩ := ih q xs r a2 hr
        refine ⟨by omega, b2, fun d2 p2 hs => ?_⟩
        have e1 := a3 d2 p2 (sameBytes_restrict hs b1)
        have e2 := b3 d2 (p2 + (q - p1)) (sameBytes_shift hs (by omega))
        simp only [rdvs, e1, e2]
        rw [show p2 + (q - p1) + (r - q) = p2 + (r - p1) by omega]

theorem rdList_local : Stmt_rdListLocal := by
  intro d1 p1 v q1 h
  unfold rdList at h
  split at h
  · exact absurd h (by simp)
  · rename_i n q hn
    obtain ⟨a1, a2, a3⟩ := rdv_local d1 p1 n q hn
    obtain ⟨b1, b2, b3⟩ := rdvs_local d1 n q v q1 a2 h
    refine ⟨by omega, b2, fun d2 p2 hs => ?_⟩
    have e1 := a3 d2 p2 (sameBytes_restrict hs b1)
    have e2 := b3 d2 (p2 + (q - p1)) (sameBytes_shift hs (by omega))
    unfold rdList
    rw [e1]
    simp only
    rw [e2]
    rw [show p2 + (q - p1) + (q1 - q) = p2 + (q1 - p1) by omega]

/-! ### rdPairs -/

theorem rdPairs_local : Stmt_rdPairsLocal := by
  intro d1 k
  induction k with
  | zero =>
    intro p1 v q1 hp h
    simp only [rdPairs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, hp, fun d2 p2 _ => by simp [rdPairs]⟩
  | succ k ih =>
    intro p1 v q1 hp h
    simp only [rdPairs] at h
    split at h
    · exact absurd h (by simp)
    · rename_i a q ha
      split at h
      · exact absurd h (by simp)
      · rename_i b r hb
        split at h
        · exact absurd h (by simp)
        · rename_i xs s hxs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          obtain ⟨a1, a2, a3⟩ := rdv_local d1 p1 a q ha
          obtain ⟨b1, b2, b3⟩ := rdv_local d1 q b r hb
          obtain ⟨c1, c2, c3⟩ := ih r xs s b2 hxs
          refine ⟨by omega, c2, fun d2 p2 hs => ?_⟩
          have e1 := a3 d2 p2 (sameBytes_restrict hs (by omega))
          have e2 := b3 d2 (p2 + (q - p1)) (sameBytes_restrict (sameBytes_shift hs (by omega)) (by omega))
          have e3 := c3 d2 (p2 + (q - p1) + (r - q)) (by
            have := sameBytes_shift hs (show p1 ≤ r by omega)
            simpa [show p2 + (q - p1) + (r - q) = p2 + (r - p1) by omega] using this)
          simp only [rdPairs, e1, e2, e3]
          rw [show p2 + (q - p1) + (r - q) + (s - r) = p2 + (s - p1) by omega]

end Exec
end Code
end CDCert
