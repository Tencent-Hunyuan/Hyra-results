/-
TwoLevel/FastP2Loc.lean — Stage-1 P2 refinement invariant LocInv: the UInt32 `loc` array tracks the frozen Nat
`availMask avail touch[d]`. Mathlib-free. Imports ExecFastP2 (defs) and
the frozen ExecFastCore (availMask). 0 sorry / 0 axiom / 0 unsafe / 0 partial / 0 extern.
Owns: the bitmask bridge, LocInv, initLoc_locInv, sel/desel/restore preservation, and the K / pairOK / S0 corollaries
that FastP2Leaf and FastP2Main consume.
-/
import TwoLevel.ExecFastP2

namespace CDCert
namespace TwoLevel
namespace ExecP2
open CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF

/-! ## 1. UInt32 ↔ Nat bridge for availMask32 (validated) -/

/-- For a list `L` processed from bit `b = 2^k` with `k + L.length ≤ 32` and an accumulator below `2^k`, the UInt32
fold `availMask32` and the frozen Nat fold `availMask` agree on `.toNat`. -/
theorem availMask32_toNat (avail : ByteArray) :
    ∀ (L : List Nat) (b acc : UInt32) (k : Nat),
      b.toNat = 2 ^ k → k + L.length ≤ 32 → acc.toNat < 2 ^ k →
      (availMask32 avail L b acc).toNat = availMask avail L b.toNat acc.toNat := by
  intro L
  induction L with
  | nil => intro b acc k _ _ _; simp [availMask32, availMask]
  | cons c cs ih =>
    intro b acc k hb hlen hacc
    have key : ∀ (acc' : UInt32), acc'.toNat = (if avail.get! c == 1 then acc.toNat + 2^k else acc.toNat) →
        (availMask32 avail cs (b <<< 1) acc').toNat
          = availMask avail cs (b.toNat + b.toNat) acc'.toNat := by
      intro acc' hacc'
      cases cs with
      | nil => simp [availMask32, availMask]
      | cons c' cs' =>
        have hlen' : k + 1 + (c' :: cs').length ≤ 32 := by simp only [List.length_cons] at hlen ⊢; omega
        have hshift : (b <<< (1:UInt32)).toNat = 2 ^ (k+1) := by
          have h1 : ((1:UInt32).toNat % 32) = 1 := by decide
          have e1 : (2^k) <<< 1 = 2^(k+1) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]
          rw [UInt32.toNat_shiftLeft, hb, h1, e1]
          exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by simp only [List.length_cons] at hlen'; omega))
        have hbtwo : b.toNat + b.toNat = 2^(k+1) := by rw [hb, Nat.pow_succ]; omega
        have hacc'k1 : acc'.toNat < 2^(k+1) := by rw [hacc', Nat.pow_succ]; split <;> omega
        have hih := ih (b <<< 1) acc' (k+1) hshift hlen' hacc'k1
        rw [hih, hshift, hbtwo]
    have hupd : (if avail.get! c == 1 then acc ||| b else acc).toNat
                = (if avail.get! c == 1 then acc.toNat + 2^k else acc.toNat) := by
      split
      · rw [UInt32.toNat_or, hb, Nat.or_two_pow_eq_add_of_lt hacc]
      · rfl
    simp only [availMask32, availMask]
    rw [key (if avail.get! c == 1 then acc ||| b else acc) hupd, hupd, hb]

/-! ## 2. LocInv and initLoc -/

/-- Foldl-max dominates its init and every member. -/
theorem le_foldl_max (l : List (List Nat)) : ∀ (a : Nat),
    a ≤ l.foldl (fun acc x => max acc x.length) a ∧
    ∀ x ∈ l, x.length ≤ l.foldl (fun acc x => max acc x.length) a := by
  induction l with
  | nil => intro a; exact ⟨Nat.le_refl a, by simp⟩
  | cons hd tl ih =>
    intro a
    refine ⟨Nat.le_trans (Nat.le_max_left a (List.length hd)) (ih (max a (List.length hd))).1, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with h | h
    · subst h; exact Nat.le_trans (Nat.le_max_right a (List.length y)) (ih (max a (List.length y))).1
    · exact (ih (max a (List.length hd))).2 y h

/-- `touch[d]` fits in the global max. -/
theorem len_touch_le_max (M : Mx) (d : Nat) : (M.touch.getD d []).length ≤ maxTouchLen M.touch := by
  unfold maxTouchLen
  rw [← Array.foldl_toList]
  by_cases hd : d < M.touch.size
  · rw [show M.touch.getD d [] = M.touch[d] from (Array.getElem_eq_getD []).symm]
    exact (le_foldl_max M.touch.toList 0).2 _ (Array.getElem_mem_toList hd)
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; simp

/-- **LocInv**: `loc[d]` (UInt32) is the Nat bitmask `availMask avail touch[d]` for every detector `d < M.m`. -/
def LocInv (M : Mx) (avail : ByteArray) (loc : Array UInt32) : Prop :=
  loc.size = M.m ∧ ∀ d, d < M.m → (loc.getD d 0).toNat = availMask avail (M.touch.getD d []) 1 0

/-- `initLoc` establishes `LocInv` when every touch list fits in 32 bits. -/
theorem initLoc_locInv (M : Mx) (avail : ByteArray) (hmax : maxTouchLen M.touch ≤ 32) :
    LocInv M avail (initLoc M avail) := by
  constructor
  · unfold initLoc; simp
  · intro d hd
    unfold initLoc
    rw [(Array.getElem_eq_getD (h := by simp [hd]) 0).symm, Array.getElem_ofFn]
    have hlen : 0 + (M.touch.getD d []).length ≤ 32 := by
      have := len_touch_le_max M d; omega
    have := availMask32_toNat avail (M.touch.getD d []) 1 0 0 (by decide) hlen (by decide)
    rw [this, show (1:UInt32).toNat = 1 from by decide, show (0:UInt32).toNat = 0 from by decide]
