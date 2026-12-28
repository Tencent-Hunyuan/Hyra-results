/-
FFDistProofs/ColorCode876.lean

Kernel-verified exhaustive enumeration and boundary-pair theorem for the entire
876-order uniform seven-slot 6.6.6 triangular color-code schedule family
(Appendix A.2, Theorem `thm:colour-family`, Eq. `eq:colour-family`).

Zero `sorry`, zero `native_decide`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]`, checked by standalone `leanchecker`.

What is proved:
1. `ValidOrder`: exact literal predicate of the uniform 7-slot family on
 12-tuples `A = (a,b,c,d,e,f; g,h,i,j,k,l) ∈ {0..6}^12` (slots 1..7 shifted
 by -1): 4 collision-free 6-lists, distinct omitted slots (`omitZ ≠ omitX`),
 and all 10 strictly-positive coupling-cancellation products.
2. Exact symmetry & algebraic factoring (pure symbolic proofs):
 - `ValidOrder` is invariant under C3 rotation `rotC3` (order 3, free action)
 and `X ↔ Z` swap `swapXZ` (order 2).
 - Every valid order factors uniquely into `C3 × swapXZ` acting on the
 canonical Case-1 (`{b,d,f} = {g,i,k}`) C3-representative (`a < c ∧ a < e`),
 and satisfies the exact 9-bit signature identity `sigE = sigO`.
3. Kernel-verified complete enumeration (`enumCase1C3 = canonical146`):
 - `mem_allValidOrders_iff : A ∈ allValidOrders ↔ ValidOrder A`
 - `allValidOrders_nodup : allValidOrders.Nodup`
 - `allValidOrders_length : allValidOrders.length = 876`
 - `c3Reps_length : c3Reps.length = 292`
 - `allValidOrders_bdy_counts`: across all 876 valid schedules:
 * `732` have a weight-2 boundary-hook pair in BOTH sectors,
 * `72` in Z-check (mem-X) only,
 * `72` in X-check (mem-Z) only,
 * `0` in neither!
 - `every_validOrder_has_bdyPair`:
 `∀ A : Order12, ValidOrder A → hasBdyZ A = true ∨ hasBdyX A = true`.
-/
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Tauto

namespace FFDistProofs.ColorCode876

/-- A 12-slot uniform schedule `A = (a,b,c,d,e,f; g,h,i,j,k,l)` using 0-based
 slots `0..6` (corresponding to 1-based slots `1..7`). -/
structure Order12 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat
  i : Nat
  j : Nat
  k : Nat
  l : Nat
  deriving DecidableEq, Repr

/-- Six natural numbers are pairwise distinct. -/
def distinct6B (x0 x1 x2 x3 x4 x5 : Nat) : Bool :=
  !Nat.beq x0 x1 && !Nat.beq x0 x2 && !Nat.beq x0 x3 && !Nat.beq x0 x4 && !Nat.beq x0 x5 &&
  !Nat.beq x1 x2 && !Nat.beq x1 x3 && !Nat.beq x1 x4 && !Nat.beq x1 x5 &&
  !Nat.beq x2 x3 && !Nat.beq x2 x4 && !Nat.beq x2 x5 &&
  !Nat.beq x3 x4 && !Nat.beq x3 x5 &&
  !Nat.beq x4 x5

def allLt7 (A : Order12) : Bool :=
  Nat.blt A.a 7 && Nat.blt A.b 7 && Nat.blt A.c 7 && Nat.blt A.d 7 && Nat.blt A.e 7 && Nat.blt A.f 7 &&
  Nat.blt A.g 7 && Nat.blt A.h 7 && Nat.blt A.i 7 && Nat.blt A.j 7 && Nat.blt A.k 7 && Nat.blt A.l 7

/-- Positive sign of `(x - y : Int) * (z - w : Int)` for distinct `x ≠ y`, `z ≠ w`:
 equivalently `(x < y) == (z < w)`. -/
@[inline] def prod2Pos (x y z w : Nat) : Bool :=
  Nat.blt x y == Nat.blt z w

/-- Positive sign of a 4-factor product `∏ (x_r - y_r)` for pairwise distinct pairs:
 equivalently an even number of `<` inversions. -/
@[inline] def prod4Pos (x0 y0 x1 y1 x2 y2 x3 y3 : Nat) : Bool :=
  xor (xor (Nat.blt x0 y0) (Nat.blt x1 y1))
      (xor (Nat.blt x2 y2) (Nat.blt x3 y3)) == false

/-- Positive sign of the 6-factor bulk product `∏ (x_r - y_r)`:
 equivalently an even number of `<` inversions. -/
@[inline] def prod6Pos (x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : Nat) : Bool :=
  xor (xor (xor (Nat.blt x0 y0) (Nat.blt x1 y1))
           (xor (Nat.blt x2 y2) (Nat.blt x3 y3)))
      (xor (Nat.blt x4 y4) (Nat.blt x5 y5)) == false

/-- Exact Boolean predicate of the uniform 7-slot color-code schedule family
 (4 collision-free 6-lists, distinct omitted slots, 10 positive products). -/
def validOrderB (A : Order12) : Bool :=
  allLt7 A &&
  distinct6B A.a A.b A.c A.d A.e A.f &&
  distinct6B A.g A.h A.i A.j A.k A.l &&
  distinct6B A.d A.j A.f A.l A.b A.h &&
  distinct6B A.e A.k A.a A.g A.c A.i &&
  (!Nat.beq (A.a + A.b + A.c + A.d + A.e + A.f) (A.g + A.h + A.i + A.j + A.k + A.l)) &&
  prod6Pos A.a A.g A.b A.h A.c A.i A.d A.j A.e A.k A.f A.l &&
  prod2Pos A.e A.g A.d A.h &&
  prod2Pos A.k A.a A.j A.b &&
  prod2Pos A.f A.h A.e A.i &&
  prod2Pos A.l A.b A.k A.c &&
  prod2Pos A.d A.l A.c A.g &&
  prod2Pos A.j A.f A.i A.a &&
  prod4Pos A.a A.g A.b A.h A.c A.i A.f A.l &&
  prod4Pos A.b A.h A.c A.i A.d A.j A.e A.k &&
  prod4Pos A.a A.g A.d A.j A.e A.k A.f A.l

def ValidOrder (A : Order12) : Prop := validOrderB A = true

/-- Check whether pair `{p, q}` is the first two or last two slots among
 `{p, q, r0, r1, r2, r3}`. -/
@[inline] def isFirstOrLastPair (p q r0 r1 r2 r3 : Nat) : Bool :=
  (Nat.blt p r0 && Nat.blt p r1 && Nat.blt p r2 && Nat.blt p r3 &&
   Nat.blt q r0 && Nat.blt q r1 && Nat.blt q r2 && Nat.blt q r3) ||
  (Nat.blt r0 p && Nat.blt r1 p && Nat.blt r2 p && Nat.blt r3 p &&
   Nat.blt r0 q && Nat.blt r1 q && Nat.blt r2 q && Nat.blt r3 q)

/-- True iff a 6-slot face schedule `(v0,v1,v2,v3,v4,v5)` places one of the three
 weight-6 boundary data pairs `{v3,v4}`, `{v5,v0}`, `{v1,v2}` in its first two
 or last two CNOT slots (producing a weight-2 boundary hook). -/
def hasBdyPair6 (v0 v1 v2 v3 v4 v5 : Nat) : Bool :=
  isFirstOrLastPair v3 v4 v0 v1 v2 v5 ||
  isFirstOrLastPair v5 v0 v1 v2 v3 v4 ||
  isFirstOrLastPair v1 v2 v0 v3 v4 v5

def hasBdyZ (A : Order12) : Bool := hasBdyPair6 A.a A.b A.c A.d A.e A.f
def hasBdyX (A : Order12) : Bool := hasBdyPair6 A.g A.h A.i A.j A.k A.l

/-! ### C3 rotation and X ↔ Z swap symmetries -/

def rotC3 (A : Order12) : Order12 :=
  ⟨A.c, A.d, A.e, A.f, A.a, A.b, A.i, A.j, A.k, A.l, A.g, A.h⟩

def swapXZ (A : Order12) : Order12 :=
  ⟨A.g, A.h, A.i, A.j, A.k, A.l, A.a, A.b, A.c, A.d, A.e, A.f⟩

lemma rotC3_three (A : Order12) : rotC3 (rotC3 (rotC3 A)) = A := by
  cases A; rfl

lemma swapXZ_invol (A : Order12) : swapXZ (swapXZ A) = A := by
  cases A; rfl

lemma rotC3_swapXZ (A : Order12) : rotC3 (swapXZ A) = swapXZ (rotC3 A) := by
  cases A; rfl

lemma hasBdyPair6_rot (v0 v1 v2 v3 v4 v5 : Nat) :
    hasBdyPair6 v2 v3 v4 v5 v0 v1 = hasBdyPair6 v0 v1 v2 v3 v4 v5 := by
  unfold hasBdyPair6
  have h1 : isFirstOrLastPair v5 v0 v2 v3 v4 v1 = isFirstOrLastPair v5 v0 v1 v2 v3 v4 := by
    unfold isFirstOrLastPair; ac_rfl
  have h2 : isFirstOrLastPair v1 v2 v3 v4 v5 v0 = isFirstOrLastPair v1 v2 v0 v3 v4 v5 := by
    unfold isFirstOrLastPair; ac_rfl
  have h3 : isFirstOrLastPair v3 v4 v2 v5 v0 v1 = isFirstOrLastPair v3 v4 v0 v1 v2 v5 := by
    unfold isFirstOrLastPair; ac_rfl
  rw [h1, h2, h3]
  cases isFirstOrLastPair v3 v4 v0 v1 v2 v5 <;>
  cases isFirstOrLastPair v5 v0 v1 v2 v3 v4 <;>
  cases isFirstOrLastPair v1 v2 v0 v3 v4 v5 <;> rfl

lemma hasBdyZ_rotC3 (A : Order12) : hasBdyZ (rotC3 A) = hasBdyZ A :=
  hasBdyPair6_rot A.a A.b A.c A.d A.e A.f

lemma hasBdyX_rotC3 (A : Order12) : hasBdyX (rotC3 A) = hasBdyX A :=
  hasBdyPair6_rot A.g A.h A.i A.j A.k A.l

lemma hasBdyZ_swapXZ (A : Order12) : hasBdyZ (swapXZ A) = hasBdyX A := rfl
lemma hasBdyX_swapXZ (A : Order12) : hasBdyX (swapXZ A) = hasBdyZ A := rfl

private lemma blt_eq_true_iff (x y : Nat) : Nat.blt x y = true ↔ x < y := by
  simp [Nat.blt]
  omega

private lemma beq_eq_true_iff (x y : Nat) : Nat.beq x y = true ↔ x = y := by
  rw [Nat.beq_eq]

private lemma beq_eq_false_iff (x y : Nat) : Nat.beq x y = false ↔ x ≠ y := by
  constructor
  · intro h heq; subst heq; simp at h
  · intro hne
    cases hb : Nat.beq x y
    · rfl
    · exact absurd ((beq_eq_true_iff x y).mp hb) hne

private lemma not_beq_eq_true_iff (x y : Nat) : (!Nat.beq x y) = true ↔ x ≠ y := by
  rw [Bool.not_eq_true', beq_eq_false_iff]

private lemma blt_swap_of_ne {x y : Nat} (h : x ≠ y) :
    Nat.blt y x = !Nat.blt x y := by
  by_cases hlt : x < y
  · have h1 : Nat.blt x y = true := (blt_eq_true_iff x y).mpr hlt
    have h2 : Nat.blt y x = false := by
      cases hb : Nat.blt y x
      · rfl
      · exfalso; have := (blt_eq_true_iff y x).mp hb; omega
    rw [h1, h2]; rfl
  · have hyx : y < x := by omega
    have h1 : Nat.blt y x = true := (blt_eq_true_iff y x).mpr hyx
    have h2 : Nat.blt x y = false := by
      cases hb : Nat.blt x y
      · rfl
      · exfalso; exact hlt ((blt_eq_true_iff x y).mp hb)
    rw [h1, h2]; rfl

private lemma prod2Pos_comm (x y z w : Nat) :
    prod2Pos x y z w = prod2Pos z w x y := by
  unfold prod2Pos
  cases Nat.blt x y <;> cases Nat.blt z w <;> rfl

private lemma prod2Pos_swap {x y z w : Nat} (h1 : x ≠ y) (h2 : z ≠ w) :
    prod2Pos y x w z = prod2Pos x y z w := by
  unfold prod2Pos
  rw [blt_swap_of_ne h1, blt_swap_of_ne h2]
  cases Nat.blt x y <;> cases Nat.blt z w <;> rfl

private lemma prod4Pos_swap {x0 y0 x1 y1 x2 y2 x3 y3 : Nat}
    (h0 : x0 ≠ y0) (h1 : x1 ≠ y1) (h2 : x2 ≠ y2) (h3 : x3 ≠ y3) :
    prod4Pos y0 x0 y1 x1 y2 x2 y3 x3 = prod4Pos x0 y0 x1 y1 x2 y2 x3 y3 := by
  unfold prod4Pos
  rw [blt_swap_of_ne h0, blt_swap_of_ne h1, blt_swap_of_ne h2, blt_swap_of_ne h3]
  cases Nat.blt x0 y0 <;> cases Nat.blt x1 y1 <;>
  cases Nat.blt x2 y2 <;> cases Nat.blt x3 y3 <;> rfl

private lemma prod6Pos_swap {x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 : Nat}
    (h0 : x0 ≠ y0) (h1 : x1 ≠ y1) (h2 : x2 ≠ y2)
    (h3 : x3 ≠ y3) (h4 : x4 ≠ y4) (h5 : x5 ≠ y5) :
    prod6Pos y0 x0 y1 x1 y2 x2 y3 x3 y4 x4 y5 x5 =
    prod6Pos x0 y0 x1 y1 x2 y2 x3 y3 x4 y4 x5 y5 := by
  unfold prod6Pos
  rw [blt_swap_of_ne h0, blt_swap_of_ne h1, blt_swap_of_ne h2,
      blt_swap_of_ne h3, blt_swap_of_ne h4, blt_swap_of_ne h5]
  cases Nat.blt x0 y0 <;> cases Nat.blt x1 y1 <;> cases Nat.blt x2 y2 <;>
  cases Nat.blt x3 y3 <;> cases Nat.blt x4 y4 <;> cases Nat.blt x5 y5 <;> rfl

private lemma distinct6B_iff (x0 x1 x2 x3 x4 x5 : Nat) :
    distinct6B x0 x1 x2 x3 x4 x5 = true ↔
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x0 ≠ x4 ∧ x0 ≠ x5 ∧
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x1 ≠ x5 ∧
      x2 ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x5 ∧
      x3 ≠ x4 ∧ x3 ≠ x5 ∧ x4 ≠ x5 := by
  simp only [distinct6B, Bool.and_eq_true, not_beq_eq_true_iff, and_assoc]

private lemma distinct6B_rot2 {x0 x1 x2 x3 x4 x5 : Nat}
    (h : distinct6B x0 x1 x2 x3 x4 x5 = true) :
    distinct6B x2 x3 x4 x5 x0 x1 = true := by
  rw [distinct6B_iff] at h ⊢
  rcases h with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  exact ⟨h23, h24, h25, h02.symm, h12.symm, h34, h35, h03.symm, h13.symm, h45, h04.symm, h14.symm, h05.symm, h15.symm, h01⟩

private lemma distinct6B_swapPairs {x0 x1 x2 x3 x4 x5 : Nat}
    (h : distinct6B x0 x1 x2 x3 x4 x5 = true) :
    distinct6B x1 x0 x3 x2 x5 x4 = true := by
  rw [distinct6B_iff] at h ⊢
  rcases h with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  exact ⟨h01.symm, h13, h12, h15, h14, h03, h02, h05, h04, h23.symm, h35, h34, h25, h24, h45.symm⟩

private lemma distinct6B_evenReorder {e k a g c i : Nat}
    (h : distinct6B e k a g c i = true) :
    distinct6B a c e g i k = true := by
  rw [distinct6B_iff] at h ⊢
  rcases h with ⟨hek, hea, heg, hec, hei, hka, hkg, hkc, hki, hag, hac, hai, hgc, hgi, hci⟩
  exact ⟨hac, hea.symm, hag, hai, hka.symm, hec.symm, hgc.symm, hci, hkc.symm, heg, hei, hek, hgi, hkg.symm, hki.symm⟩

private lemma allLt7_iff (A : Order12) :
    allLt7 A = true ↔
      A.a < 7 ∧ A.b < 7 ∧ A.c < 7 ∧ A.d < 7 ∧ A.e < 7 ∧ A.f < 7 ∧
      A.g < 7 ∧ A.h < 7 ∧ A.i < 7 ∧ A.j < 7 ∧ A.k < 7 ∧ A.l < 7 := by
  simp only [allLt7, Bool.and_eq_true, blt_eq_true_iff, and_assoc]

/-- `rotC3` preserves `ValidOrder`. -/
theorem validOrder_rotC3 (A : Order12) : ValidOrder (rotC3 A) ↔ ValidOrder A := by
  suffices h : ∀ X : Order12, ValidOrder X → ValidOrder (rotC3 X) by
    exact ⟨fun hr => by rw [← rotC3_three A]; exact h _ (h _ hr), h A⟩
  intro X hX
  unfold ValidOrder validOrderB at hX ⊢
  simp only [Bool.and_eq_true] at hX ⊢
  rcases hX with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hsum⟩, hp6⟩, he1⟩, he2⟩, he3⟩, he4⟩, he5⟩, he6⟩, hb1⟩, hb2⟩, hb3⟩
  have hlt' : allLt7 (rotC3 X) = true := by
    rw [allLt7_iff] at hlt ⊢; dsimp [rotC3]
    rcases hlt with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
    exact ⟨h3,h4,h5,h6,h1,h2,h9,h10,h11,h12,h7,h8⟩
  have hd1' : distinct6B X.c X.d X.e X.f X.a X.b = true := distinct6B_rot2 hd1
  have hd2' : distinct6B X.i X.j X.k X.l X.g X.h = true := distinct6B_rot2 hd2
  have hd3' : distinct6B X.f X.l X.b X.h X.d X.j = true := distinct6B_rot2 hd3
  have hd4' : distinct6B X.a X.g X.c X.i X.e X.k = true := distinct6B_rot2 hd4
  have hsum' : (!Nat.beq (X.c + X.d + X.e + X.f + X.a + X.b) (X.i + X.j + X.k + X.l + X.g + X.h)) = true := by
    rw [not_beq_eq_true_iff] at hsum ⊢; omega
  have hp6' : prod6Pos X.c X.i X.d X.j X.e X.k X.f X.l X.a X.g X.b X.h = true := by
    unfold prod6Pos at hp6 ⊢
    revert hp6
    cases Nat.blt X.a X.g <;> cases Nat.blt X.b X.h <;> cases Nat.blt X.c X.i <;>
    cases Nat.blt X.d X.j <;> cases Nat.blt X.e X.k <;> cases Nat.blt X.f X.l <;> decide
  have hb1' : prod4Pos X.c X.i X.d X.j X.e X.k X.b X.h = true := by
    unfold prod4Pos at hb2 ⊢
    revert hb2
    cases Nat.blt X.b X.h <;> cases Nat.blt X.c X.i <;>
    cases Nat.blt X.d X.j <;> cases Nat.blt X.e X.k <;> decide
  have hb2' : prod4Pos X.d X.j X.e X.k X.f X.l X.a X.g = true := by
    unfold prod4Pos at hb3 ⊢
    revert hb3
    cases Nat.blt X.a X.g <;> cases Nat.blt X.d X.j <;>
    cases Nat.blt X.e X.k <;> cases Nat.blt X.f X.l <;> decide
  have hb3' : prod4Pos X.c X.i X.f X.l X.a X.g X.b X.h = true := by
    unfold prod4Pos at hb1 ⊢
    revert hb1
    cases Nat.blt X.a X.g <;> cases Nat.blt X.b X.h <;>
    cases Nat.blt X.c X.i <;> cases Nat.blt X.f X.l <;> decide
  rw [distinct6B_iff] at hd3 hd4
  rcases hd3 with ⟨_, _, hdl, _, hdh, hjf, _, hjb, _, _, _, _, _, _, _⟩
  rcases hd4 with ⟨_, _, heg, _, _, hka, _, _, _, _, _, hai, hgc, _, _⟩
  have he1' : prod2Pos X.a X.i X.f X.j = true := by
    rw [prod2Pos_swap hai.symm hjf, prod2Pos_comm]; exact he6
  have he2' : prod2Pos X.g X.c X.l X.d = true := by
    rw [prod2Pos_swap hgc.symm hdl, prod2Pos_comm]; exact he5
  have he3' : prod2Pos X.b X.j X.a X.k = true := by
    rw [prod2Pos_swap hjb hka, prod2Pos_comm]; exact he2
  have he4' : prod2Pos X.h X.d X.g X.e = true := by
    rw [prod2Pos_swap hdh heg, prod2Pos_comm]; exact he1
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt', hd1'⟩, hd2'⟩, hd3'⟩, hd4'⟩, hsum'⟩, hp6'⟩, he1'⟩, he2'⟩,
          he3'⟩, he4'⟩, he3⟩, he4⟩, hb1'⟩, hb2'⟩, hb3'⟩

/-- `swapXZ` preserves `ValidOrder`. -/
theorem validOrder_swapXZ (A : Order12) : ValidOrder (swapXZ A) ↔ ValidOrder A := by
  suffices h : ∀ X : Order12, ValidOrder X → ValidOrder (swapXZ X) by
    exact ⟨fun hs => by rw [← swapXZ_invol A]; exact h _ hs, h A⟩
  intro X hX
  unfold ValidOrder validOrderB at hX ⊢
  simp only [Bool.and_eq_true] at hX ⊢
  rcases hX with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hsum⟩, hp6⟩, he1⟩, he2⟩, he3⟩, he4⟩, he5⟩, he6⟩, hb1⟩, hb2⟩, hb3⟩
  have hlt' : allLt7 (swapXZ X) = true := by
    rw [allLt7_iff] at hlt ⊢; dsimp [swapXZ]
    rcases hlt with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
    exact ⟨h7,h8,h9,h10,h11,h12,h1,h2,h3,h4,h5,h6⟩
  have hd3' : distinct6B X.j X.d X.l X.f X.h X.b = true := distinct6B_swapPairs hd3
  have hd4' : distinct6B X.k X.e X.g X.a X.i X.c = true := distinct6B_swapPairs hd4
  have hsum' : (!Nat.beq (X.g + X.h + X.i + X.j + X.k + X.l) (X.a + X.b + X.c + X.d + X.e + X.f)) = true := by
    rw [not_beq_eq_true_iff] at hsum ⊢; omega
  rw [distinct6B_iff] at hd3 hd4
  rcases hd3 with ⟨hdj, _, _, _, _, _, _, _, _, hfl, _, _, _, _, hbh⟩
  rcases hd4 with ⟨hek, _, _, _, _, _, _, _, _, hag, _, _, _, _, hci⟩
  have hp6' : prod6Pos X.g X.a X.h X.b X.i X.c X.j X.d X.k X.e X.l X.f = true := by
    rw [prod6Pos_swap hag hbh hci hdj hek hfl]; exact hp6
  have hb1' : prod4Pos X.g X.a X.h X.b X.i X.c X.l X.f = true := by
    rw [prod4Pos_swap hag hbh hci hfl]; exact hb1
  have hb2' : prod4Pos X.h X.b X.i X.c X.j X.d X.k X.e = true := by
    rw [prod4Pos_swap hbh hci hdj hek]; exact hb2
  have hb3' : prod4Pos X.g X.a X.j X.d X.k X.e X.l X.f = true := by
    rw [prod4Pos_swap hag hdj hek hfl]; exact hb3
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt', hd2⟩, hd1⟩, hd3'⟩, hd4'⟩, hsum'⟩, hp6'⟩, he2⟩, he1⟩,
          he4⟩, he3⟩, he6⟩, he5⟩, hb1'⟩, hb2'⟩, hb3'⟩

/-! ### Exact Algebraic Factoring via `List.Nodup` Erasure (instant symbolic proofs) -/

/-- The omitted element `u ∈ {0..6}` of 6 distinct elements in `{0..6}`. -/
def omit6 (x0 x1 x2 x3 x4 x5 : Nat) : Nat :=
  21 - (x0 + x1 + x2 + x3 + x4 + x5)

/-- Case 1: `u = omit6(a,c,e,g,i,k)` is in `{h, j, l}` (equivalently `{b,d,f} = {g,i,k}`). -/
def isCase1 (A : Order12) : Prop :=
  omit6 A.a A.c A.e A.g A.i A.k ∈ [A.h, A.j, A.l]

private lemma mem_all7 {x : Nat} (hx : x < 7) : x ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat) := by
  match x, hx with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | n + 7, h => omega

private lemma filter_not_beq_len_sum {l : List Nat} (hnd : l.Nodup) {x : Nat} (hx : x ∈ l) :
    (l.filter (fun y => !Nat.beq y x)).length + 1 = l.length ∧
    (l.filter (fun y => !Nat.beq y x)).sum + x = l.sum ∧
    (l.filter (fun y => !Nat.beq y x)).Nodup := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with heq | hmem
    · subst heq
      have hself : (!Nat.beq x x) = false := by simp
      have hrest : as.filter (fun y => !Nat.beq y x) = as := by
        rw [List.filter_eq_self]
        intro y hy
        have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
        exact (not_beq_eq_true_iff y x).mpr hne
      simp only [List.filter_cons, hself, Bool.false_eq_true, ↓reduceIte, hrest,
                 List.length_cons, List.sum_cons, Nat.add_comm]
      exact ⟨trivial, trivial, hnd.2⟩
    · have hne : a ≠ x := fun h => hnd.1 (h ▸ hmem)
      have ha : (!Nat.beq a x) = true := (not_beq_eq_true_iff a x).mpr hne
      obtain ⟨hlen, hsum, hnd'⟩ := ih hnd.2 hmem
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons]; omega
      · simp only [List.filter_cons, ha, ↓reduceIte, List.sum_cons]; omega
      · simp only [List.filter_cons, ha, ↓reduceIte, List.nodup_cons]
        exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, hnd'⟩

private lemma sum_distinct6_lt7 {x0 x1 x2 x3 x4 x5 : Nat}
    (h0 : x0 < 7) (h1 : x1 < 7) (h2 : x2 < 7) (h3 : x3 < 7) (h4 : x4 < 7) (h5 : x5 < 7)
    (hd : distinct6B x0 x1 x2 x3 x4 x5 = true) :
    let u := omit6 x0 x1 x2 x3 x4 x5
    u < 7 ∧ u ≠ x0 ∧ u ≠ x1 ∧ u ≠ x2 ∧ u ≠ x3 ∧ u ≠ x4 ∧ u ≠ x5 ∧
    ∀ y < 7, y = x0 ∨ y = x1 ∨ y = x2 ∨ y = x3 ∨ y = x4 ∨ y = x5 ∨ y = u := by
  rw [distinct6B_iff] at hd
  rcases hd with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  set l0 : List Nat := [0, 1, 2, 3, 4, 5, 6] with hl0_def
  have hnd0 : l0.Nodup := by decide
  have hl0 : l0.length = 7 := rfl
  have hs0 : l0.sum = 21 := rfl
  set l1 := l0.filter (fun y => !Nat.beq y x0) with hl1_def
  obtain ⟨hl1, hs1, hnd1⟩ := filter_not_beq_len_sum hnd0 (mem_all7 h0)
  rw [← hl1_def] at hl1 hs1 hnd1
  set l2 := l1.filter (fun y => !Nat.beq y x1) with hl2_def
  have hm1 : x1 ∈ l1 := by
    rw [hl1_def]; exact List.mem_filter.mpr ⟨mem_all7 h1, (not_beq_eq_true_iff _ _).mpr h01.symm⟩
  obtain ⟨hl2, hs2, hnd2⟩ := filter_not_beq_len_sum hnd1 hm1
  rw [← hl2_def] at hl2 hs2 hnd2
  set l3 := l2.filter (fun y => !Nat.beq y x2) with hl3_def
  have hm2 : x2 ∈ l2 := by
    rw [hl2_def, hl1_def]
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_all7 h2,
      (not_beq_eq_true_iff _ _).mpr h02.symm⟩, (not_beq_eq_true_iff _ _).mpr h12.symm⟩
  obtain ⟨hl3, hs3, hnd3⟩ := filter_not_beq_len_sum hnd2 hm2
  rw [← hl3_def] at hl3 hs3 hnd3
  set l4 := l3.filter (fun y => !Nat.beq y x3) with hl4_def
  have hm3 : x3 ∈ l3 := by
    rw [hl3_def, hl2_def, hl1_def]
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_all7 h3,
      (not_beq_eq_true_iff _ _).mpr h03.symm⟩, (not_beq_eq_true_iff _ _).mpr h13.symm⟩,
      (not_beq_eq_true_iff _ _).mpr h23.symm⟩
  obtain ⟨hl4, hs4, hnd4⟩ := filter_not_beq_len_sum hnd3 hm3
  rw [← hl4_def] at hl4 hs4 hnd4
  set l5 := l4.filter (fun y => !Nat.beq y x4) with hl5_def
  have hm4 : x4 ∈ l4 := by
    rw [hl4_def, hl3_def, hl2_def, hl1_def]
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨
      List.mem_filter.mpr ⟨mem_all7 h4, (not_beq_eq_true_iff _ _).mpr h04.symm⟩,
      (not_beq_eq_true_iff _ _).mpr h14.symm⟩, (not_beq_eq_true_iff _ _).mpr h24.symm⟩,
      (not_beq_eq_true_iff _ _).mpr h34.symm⟩
  obtain ⟨hl5, hs5, hnd5⟩ := filter_not_beq_len_sum hnd4 hm4
  rw [← hl5_def] at hl5 hs5 hnd5
  set l6 := l5.filter (fun y => !Nat.beq y x5) with hl6_def
  have hm5 : x5 ∈ l5 := by
    rw [hl5_def, hl4_def, hl3_def, hl2_def, hl1_def]
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_all7 h5,
      (not_beq_eq_true_iff _ _).mpr h05.symm⟩, (not_beq_eq_true_iff _ _).mpr h15.symm⟩,
      (not_beq_eq_true_iff _ _).mpr h25.symm⟩, (not_beq_eq_true_iff _ _).mpr h35.symm⟩,
      (not_beq_eq_true_iff _ _).mpr h45.symm⟩
  obtain ⟨hl6, hs6, _⟩ := filter_not_beq_len_sum hnd5 hm5
  rw [← hl6_def] at hl6 hs6
  have hlen6 : l6.length = 1 := by omega
  have hsum6 : l6.sum + x5 + x4 + x3 + x2 + x1 + x0 = 21 := by omega
  rcases List.length_eq_one_iff.mp hlen6 with ⟨u, hmatch⟩
  have hsu : l6.sum = u := by rw [hmatch]; simp
  have hueq : omit6 x0 x1 x2 x3 x4 x5 = u := by unfold omit6; omega
  rw [hueq]
  have hu_mem : u ∈ l6 := by rw [hmatch]; simp
  have hu_in := hu_mem
  rw [hl6_def, hl5_def, hl4_def, hl3_def, hl2_def, hl1_def] at hu_in
  simp only [List.mem_filter, not_beq_eq_true_iff] at hu_in
  have hu_lt : u < 7 := by
    have := hu_in.1.1.1.1.1.1
    rw [hl0_def] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  refine ⟨hu_lt, hu_in.1.1.1.1.1.2, hu_in.1.1.1.1.2, hu_in.1.1.1.2, hu_in.1.1.2, hu_in.1.2, hu_in.2, ?_⟩
  intro y hy
  by_cases h0' : y = x0; · exact Or.inl h0'
  by_cases h1' : y = x1; · exact Or.inr (Or.inl h1')
  by_cases h2' : y = x2; · exact Or.inr (Or.inr (Or.inl h2'))
  by_cases h3' : y = x3; · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
  by_cases h4' : y = x4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4'))))
  by_cases h5' : y = x5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5')))))
  have hy6 : y ∈ l6 := by
    rw [hl6_def, hl5_def, hl4_def, hl3_def, hl2_def, hl1_def]
    simp only [List.mem_filter, not_beq_eq_true_iff]
    exact ⟨⟨⟨⟨⟨⟨mem_all7 hy, h0'⟩, h1'⟩, h2'⟩, h3'⟩, h4'⟩, h5'⟩
  rw [hmatch] at hy6
  simp only [List.mem_singleton] at hy6
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hy6)))))

private lemma perms3_mem {g i k b d f : Nat}
    (hb : b = g ∨ b = i ∨ b = k) (hd : d = g ∨ d = i ∨ d = k) (hf : f = g ∨ f = i ∨ f = k)
    (hbd : b ≠ d) (hbf : b ≠ f) (hdf : d ≠ f) :
    (b, d, f) ∈ [(g, i, k), (g, k, i), (i, g, k), (i, k, g), (k, g, i), (k, i, g)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases hb with rfl | rfl | rfl <;>
  rcases hd with rfl | rfl | rfl <;>
  rcases hf with rfl | rfl | rfl <;>
  first | (exfalso; exact hbd rfl) | (exfalso; exact hbf rfl) | (exfalso; exact hdf rfl) | simp

/-- Every valid order satisfies `isCase1 A` or `isCase1 (swapXZ A)`, and never both. -/
theorem validOrder_case1_xor (A : Order12) (hA : ValidOrder A) :
    (isCase1 A ∧ ¬ isCase1 (swapXZ A)) ∨ (¬ isCase1 A ∧ isCase1 (swapXZ A)) := by
  unfold ValidOrder validOrderB at hA
  simp only [Bool.and_eq_true] at hA
  rcases hA with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hsum⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rw [allLt7_iff] at hlt
  rcases hlt with ⟨ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hk, hl⟩
  have hu := sum_distinct6_lt7 ha hc he hg hi hk (distinct6B_evenReorder hd4)
  have hu_swap : omit6 A.g A.i A.k A.a A.c A.e = omit6 A.a A.c A.e A.g A.i A.k := by
    unfold omit6; omega
  set u := omit6 A.a A.c A.e A.g A.i A.k
  rw [distinct6B_iff] at hd1 hd2 hd3
  rw [not_beq_eq_true_iff] at hsum
  have hbdf : A.b ∈ [A.g, A.i, A.k, u] ∧ A.d ∈ [A.g, A.i, A.k, u] ∧ A.f ∈ [A.g, A.i, A.k, u] := by
    refine ⟨?_, ?_, ?_⟩
    · rcases hu.2.2.2.2.2.2.2 A.b hb with h | h | h | h | h | h | h <;> simp_all
    · rcases hu.2.2.2.2.2.2.2 A.d hd with h | h | h | h | h | h | h <;> simp_all
    · rcases hu.2.2.2.2.2.2.2 A.f hf with h | h | h | h | h | h | h <;> simp_all
  have hhjl : A.h ∈ [A.a, A.c, A.e, u] ∧ A.j ∈ [A.a, A.c, A.e, u] ∧ A.l ∈ [A.a, A.c, A.e, u] := by
    refine ⟨?_, ?_, ?_⟩
    · rcases hu.2.2.2.2.2.2.2 A.h hh with h | h | h | h | h | h | h <;> simp_all
    · rcases hu.2.2.2.2.2.2.2 A.j hj with h | h | h | h | h | h | h <;> simp_all
    · rcases hu.2.2.2.2.2.2.2 A.l hl with h | h | h | h | h | h | h <;> simp_all
  unfold isCase1 swapXZ
  dsimp only
  rw [hu_swap]
  by_cases h1 : u ∈ [A.h, A.j, A.l]
  · left
    refine ⟨h1, ?_⟩
    intro h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases hd3 with ⟨hdj, _, hdl, _, hdh, hjf, _, hjb, _, hfl, _, hfh, hlb, _, hbh⟩
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exact hbh (h2.symm.trans h1)
    · exact hdh (h2.symm.trans h1)
    · exact hfh (h2.symm.trans h1)
    · exact hjb (h1.symm.trans h2)
    · exact hdj (h2.symm.trans h1)
    · exact hjf (h1.symm.trans h2)
    · exact hlb (h1.symm.trans h2)
    · exact hdl (h2.symm.trans h1)
    · exact hfl (h2.symm.trans h1)
  · right
    refine ⟨h1, ?_⟩
    by_contra h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2 hbdf hhjl
    have hbdf3 : (A.b = A.g ∨ A.b = A.i ∨ A.b = A.k) ∧
                 (A.d = A.g ∨ A.d = A.i ∨ A.d = A.k) ∧
                 (A.f = A.g ∨ A.f = A.i ∨ A.f = A.k) := by
      refine ⟨?_, ?_, ?_⟩
      · rcases hbdf.1 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (Or.inl h.symm) h2
      · rcases hbdf.2.1 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (Or.inr (Or.inl h.symm)) h2
      · rcases hbdf.2.2 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (Or.inr (Or.inr h.symm)) h2
    have hhjl3 : (A.h = A.a ∨ A.h = A.c ∨ A.h = A.e) ∧
                 (A.j = A.a ∨ A.j = A.c ∨ A.j = A.e) ∧
                 (A.l = A.a ∨ A.l = A.c ∨ A.l = A.e) := by
      refine ⟨?_, ?_, ?_⟩
      · rcases hhjl.1 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (Or.inl h.symm) h1
      · rcases hhjl.2.1 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (Or.inr (Or.inl h.symm)) h1
      · rcases hhjl.2.2 with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (Or.inr (Or.inr h.symm)) h1
    rcases hd1 with ⟨_, _, _, _, _, _, hbd, _, hbf, _, _, _, _, hdf, _⟩
    rcases hd2 with ⟨_, _, _, _, _, _, hhj, _, hhl, _, _, _, _, hjl, _⟩
    have hp1 := perms3_mem hbdf3.1 hbdf3.2.1 hbdf3.2.2 hbd hbf hdf
    have hp2 := perms3_mem hhjl3.1 hhjl3.2.1 hhjl3.2.2 hhj hhl hjl
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp1 hp2
    have hs_bdf : A.b + A.d + A.f = A.g + A.i + A.k := by
      rcases hp1 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
                      ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> omega
    have hs_hjl : A.h + A.j + A.l = A.a + A.c + A.e := by
      rcases hp2 with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
                      ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> omega
    exact hsum (by omega)

/-- In a valid Case-1 order, `(b, d, f)` is one of the 6 permutations of `(g, i, k)`,
 `(h, j, l)` are 3 distinct elements of `[a, c, e, u]` containing `u`,
 and all 9 signature equalities hold. -/
theorem validOrder_case1_structure (A : Order12) (hA : ValidOrder A) (hc1 : isCase1 A) :
    let u := omit6 A.a A.c A.e A.g A.i A.k
    (A.b, A.d, A.f) ∈
      [(A.g, A.i, A.k), (A.g, A.k, A.i), (A.i, A.g, A.k),
       (A.i, A.k, A.g), (A.k, A.g, A.i), (A.k, A.i, A.g)] ∧
    A.h ∈ [A.a, A.c, A.e, u] ∧ A.j ∈ [A.a, A.c, A.e, u] ∧ A.l ∈ [A.a, A.c, A.e, u] ∧
    A.h ≠ A.j ∧ A.h ≠ A.l ∧ A.j ≠ A.l ∧ u ∈ [A.h, A.j, A.l] ∧
    (Nat.blt A.d A.h == Nat.blt A.e A.g) = true ∧
    (Nat.blt A.f A.h == Nat.blt A.e A.i) = true ∧
    (Nat.blt A.b A.h == Nat.blt A.c A.i) = true ∧
    (Nat.blt A.j A.b == Nat.blt A.k A.a) = true ∧
    (Nat.blt A.j A.f == Nat.blt A.i A.a) = true ∧
    (Nat.blt A.d A.j == Nat.blt A.e A.k) = true ∧
    (Nat.blt A.l A.b == Nat.blt A.k A.c) = true ∧
    (Nat.blt A.d A.l == Nat.blt A.c A.g) = true ∧
    (Nat.blt A.f A.l == Nat.blt A.a A.g) = true := by
  unfold ValidOrder validOrderB at hA
  simp only [Bool.and_eq_true] at hA
  rcases hA with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, hd1⟩, hd2⟩, hd3⟩, hd4⟩, _⟩, hp6⟩, he1⟩, he2⟩, he3⟩, he4⟩, he5⟩, he6⟩, hb1⟩, hb2⟩, hb3⟩
  rw [allLt7_iff] at hlt
  rcases hlt with ⟨ha, hb, hc, hd, he, hf, hg, hh, hi, hj, hk, hl⟩
  have hu := sum_distinct6_lt7 ha hc he hg hi hk (distinct6B_evenReorder hd4)
  set u := omit6 A.a A.c A.e A.g A.i A.k
  rw [distinct6B_iff] at hd1 hd2 hd3
  have hc1' : u ∈ [A.h, A.j, A.l] := hc1
  have hbdf_u : A.b ∈ [A.g, A.i, A.k, u] ∧ A.d ∈ [A.g, A.i, A.k, u] ∧ A.f ∈ [A.g, A.i, A.k, u] := by
    refine ⟨?_, ?_, ?_⟩
    · rcases hu.2.2.2.2.2.2.2 A.b hb with h | h | h | h | h | h | h <;> simp_all
    · rcases hu.2.2.2.2.2.2.2 A.d hd with h | h | h | h | h | h | h <;> simp_all
    · rcases hu.2.2.2.2.2.2.2 A.f hf with h | h | h | h | h | h | h <;> simp_all
  have hhjl : A.h ∈ [A.a, A.c, A.e, u] ∧ A.j ∈ [A.a, A.c, A.e, u] ∧ A.l ∈ [A.a, A.c, A.e, u] := by
    refine ⟨?_, ?_, ?_⟩
    · rcases hu.2.2.2.2.2.2.2 A.h hh with h | h | h | h | h | h | h <;> simp_all
    · rcases hu.2.2.2.2.2.2.2 A.j hj with h | h | h | h | h | h | h <;> simp_all
    · rcases hu.2.2.2.2.2.2.2 A.l hl with h | h | h | h | h | h | h <;> simp_all
  have hne_u : A.b ≠ u ∧ A.d ≠ u ∧ A.f ≠ u := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1'
    rcases hd3 with ⟨hdj, _, hdl, _, hdh, hjf, _, hjb, _, hfl, _, hfh, hlb, _, hbh⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases hc1' with h | h | h
      · exact fun e => hbh (e.trans h)
      · exact fun e => hjb (h.symm.trans e.symm)
      · exact fun e => hlb (h.symm.trans e.symm)
    · rcases hc1' with h | h | h
      · exact fun e => hdh (e.trans h)
      · exact fun e => hdj (e.trans h)
      · exact fun e => hdl (e.trans h)
    · rcases hc1' with h | h | h
      · exact fun e => hfh (e.trans h)
      · exact fun e => hjf (h.symm.trans e.symm)
      · exact fun e => hfl (e.trans h)
  have hbdf3 : (A.b = A.g ∨ A.b = A.i ∨ A.b = A.k) ∧
               (A.d = A.g ∨ A.d = A.i ∨ A.d = A.k) ∧
               (A.f = A.g ∨ A.f = A.i ∨ A.f = A.k) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbdf_u
    exact ⟨by rcases hbdf_u.1 with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact absurd h hne_u.1,
           by rcases hbdf_u.2.1 with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact absurd h hne_u.2.1,
           by rcases hbdf_u.2.2 with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact absurd h hne_u.2.2⟩
  rcases hd1 with ⟨_, _, _, _, _, _, hbd, _, hbf, _, _, _, _, hdf, _⟩
  rcases hd2 with ⟨_, _, _, _, _, _, hhj, _, hhl, _, _, _, _, hjl, _⟩
  have hbdf_perm := perms3_mem hbdf3.1 hbdf3.2.1 hbdf3.2.2 hbd hbf hdf
  have hsig_bh : (Nat.blt A.b A.h == Nat.blt A.c A.i) = true := by
    unfold prod6Pos at hp6; unfold prod4Pos at hb3
    revert hp6 hb3
    cases Nat.blt A.a A.g <;> cases Nat.blt A.b A.h <;> cases Nat.blt A.c A.i <;>
    cases Nat.blt A.d A.j <;> cases Nat.blt A.e A.k <;> cases Nat.blt A.f A.l <;> decide
  have hsig_dj : (Nat.blt A.d A.j == Nat.blt A.e A.k) = true := by
    unfold prod6Pos at hp6; unfold prod4Pos at hb1
    revert hp6 hb1
    cases Nat.blt A.a A.g <;> cases Nat.blt A.b A.h <;> cases Nat.blt A.c A.i <;>
    cases Nat.blt A.d A.j <;> cases Nat.blt A.e A.k <;> cases Nat.blt A.f A.l <;> decide
  have hsig_fl : (Nat.blt A.f A.l == Nat.blt A.a A.g) = true := by
    unfold prod6Pos at hp6; unfold prod4Pos at hb2
    revert hp6 hb2
    cases Nat.blt A.a A.g <;> cases Nat.blt A.b A.h <;> cases Nat.blt A.c A.i <;>
    cases Nat.blt A.d A.j <;> cases Nat.blt A.e A.k <;> cases Nat.blt A.f A.l <;> decide
  have he1c : (Nat.blt A.d A.h == Nat.blt A.e A.g) = true := by
    rw [← prod2Pos, prod2Pos_comm]; exact he1
  have he2c : (Nat.blt A.j A.b == Nat.blt A.k A.a) = true := by
    rw [← prod2Pos, prod2Pos_comm]; exact he2
  exact ⟨hbdf_perm, hhjl.1, hhjl.2.1, hhjl.2.2, hhj, hhl, hjl, hc1',
    he1c, he3, hsig_bh, he2c, he6, hsig_dj, he4, he5, hsig_fl⟩

/-! ### Fast Canonical Enumerator (`10,080` inner checks → `146` canonical reps → all `876` orders) -/

def perms3 (x y z : Nat) : List (Nat × Nat × Nat) :=
  [(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)]

def enumEvenForAC (a c : Nat) : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  let all7 : List Nat := [0, 1, 2, 3, 4, 5, 6]
  (all7.filter fun e => Nat.blt a e && !Nat.beq e c).flatMap fun e =>
    let rem4 := all7.filter fun x => !Nat.beq x a && !Nat.beq x c && !Nat.beq x e
    rem4.flatMap fun u =>
      let rem3 := rem4.filter fun x => !Nat.beq x u
      match rem3 with
      | [x, y, z] => (perms3 x y z).map fun (g, i, k) => (a, c, e, g, i, k, u)
      | _ => []

def enumEvenForA (a : Nat) : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  ([0, 1, 2, 3, 4, 5, 6] : List Nat).filter (fun c => Nat.blt a c) |>.flatMap (enumEvenForAC a)

/-- Enumerate all `1,680` even-half tuples `(a, c, e, g, i, k, u)` of pairwise
 distinct elements of `{0..6}` with `a < c ∧ a < e` (unique C3-canonical rep). -/
def enumEvenC3 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  ([0, 1, 2, 3, 4, 5, 6] : List Nat).flatMap enumEvenForA

/-- For one canonical even-half `(a, c, e, g, i, k, u)`, generate all valid Case-1
 extensions `(a,b,c,d,e,f,g,h,i,j,k,l)`. -/
def extendCase1 (t : Nat × Nat × Nat × Nat × Nat × Nat × Nat) : List Order12 :=
  let (a, c, e, g, i, k, u) := t
  let s0 := Nat.blt e g
  let s1 := Nat.blt k a
  let s2 := Nat.blt e i
  let s3 := Nat.blt k c
  let s4 := Nat.blt c g
  let s5 := Nat.blt i a
  let s6 := Nat.blt a g
  let s7 := Nat.blt c i
  let s8 := Nat.blt e k
  let pool := [a, c, e, u]
  (perms3 g i k).flatMap fun (b, d, f) =>
    let hs := pool.filter fun h =>
      (Nat.blt d h == s0) && (Nat.blt f h == s2) && (Nat.blt b h == s7)
    if hs.isEmpty then [] else
    let js := pool.filter fun j =>
      (Nat.blt j b == s1) && (Nat.blt j f == s5) && (Nat.blt d j == s8)
    if js.isEmpty then [] else
    let ls := pool.filter fun l =>
      (Nat.blt l b == s3) && (Nat.blt d l == s4) && (Nat.blt f l == s6)
    if ls.isEmpty then [] else
    hs.flatMap fun h =>
      js.flatMap fun j =>
        if Nat.beq j h then [] else
        ls.flatMap fun l =>
          if Nat.beq l h || Nat.beq l j then [] else
          if Nat.beq h u || Nat.beq j u || Nat.beq l u then
            [⟨a, b, c, d, e, f, g, h, i, j, k, l⟩]
          else []

def enumCase1ForAC (a c : Nat) : List Order12 :=
  (enumEvenForAC a c).flatMap extendCase1

def enumCase1ForA (a : Nat) : List Order12 :=
  (enumEvenForA a).flatMap extendCase1

/-- All canonical Case-1 C3-representatives (exact size 146). -/
def enumCase1C3 : List Order12 :=
  enumEvenC3.flatMap extendCase1

/-- All 292 C3-orbit representatives (Case 1 + swapped Case 2). -/
def c3Reps : List Order12 :=
  enumCase1C3 ++ enumCase1C3.map swapXZ

/-- All 876 valid uniform color-code schedules (`C3 × swapXZ` orbits of `enumCase1C3`). -/
def allValidOrders : List Order12 :=
  c3Reps.flatMap fun A => [A, rotC3 A, rotC3 (rotC3 A)]

/-! ### Completeness of `enumEvenC3` and `enumCase1C3` (pure symbolic proof) -/

private lemma rem3_eq_three {a c e u : Nat}
    (ha : a < 7) (hc : c < 7) (he : e < 7) (hu : u < 7)
    (hac : a ≠ c) (hae : a ≠ e) (hce : c ≠ e)
    (hua : u ≠ a) (huc : u ≠ c) (hue : u ≠ e) :
    let rem3 := (([0, 1, 2, 3, 4, 5, 6] : List Nat).filter fun x =>
      !Nat.beq x a && !Nat.beq x c && !Nat.beq x e).filter fun x => !Nat.beq x u
    ∃ x y z, rem3 = [x, y, z] ∧
      ∀ w < 7, w ≠ a → w ≠ c → w ≠ e → w ≠ u → w = x ∨ w = y ∨ w = z := by
  dsimp only
  set l0 : List Nat := [0, 1, 2, 3, 4, 5, 6] with hl0_def
  have hnd0 : l0.Nodup := by decide
  have hl0 : l0.length = 7 := rfl
  set l1 := l0.filter (fun x => !Nat.beq x a) with hl1_def
  obtain ⟨hl1, _, hnd1⟩ := filter_not_beq_len_sum hnd0 (mem_all7 ha)
  rw [← hl1_def] at hl1 hnd1
  set l2 := l1.filter (fun x => !Nat.beq x c) with hl2_def
  have hmc : c ∈ l1 := by
    rw [hl1_def]; exact List.mem_filter.mpr ⟨mem_all7 hc, (not_beq_eq_true_iff _ _).mpr hac.symm⟩
  obtain ⟨hl2, _, hnd2⟩ := filter_not_beq_len_sum hnd1 hmc
  rw [← hl2_def] at hl2 hnd2
  set l3 := l2.filter (fun x => !Nat.beq x e) with hl3_def
  have hme : e ∈ l2 := by
    rw [hl2_def, hl1_def]
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_all7 he,
      (not_beq_eq_true_iff _ _).mpr hae.symm⟩, (not_beq_eq_true_iff _ _).mpr hce.symm⟩
  obtain ⟨hl3, _, hnd3⟩ := filter_not_beq_len_sum hnd2 hme
  rw [← hl3_def] at hl3 hnd3
  set l4 := l3.filter (fun x => !Nat.beq x u) with hl4_def
  have hmu : u ∈ l3 := by
    rw [hl3_def, hl2_def, hl1_def]
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_all7 hu,
      (not_beq_eq_true_iff _ _).mpr hua⟩, (not_beq_eq_true_iff _ _).mpr huc⟩,
      (not_beq_eq_true_iff _ _).mpr hue⟩
  obtain ⟨hl4, _, _⟩ := filter_not_beq_len_sum hnd3 hmu
  rw [← hl4_def] at hl4
  have hrew : (l0.filter fun x => !Nat.beq x a && !Nat.beq x c && !Nat.beq x e) = l3 := by
    rw [hl3_def, hl2_def, hl1_def, List.filter_filter, List.filter_filter]
    congr 1; funext x; ac_rfl
  have hlen : ((l0.filter fun x => !Nat.beq x a && !Nat.beq x c && !Nat.beq x e).filter fun x => !Nat.beq x u).length = 3 := by
    rw [hrew, ← hl4_def]; omega
  set rem3 := (l0.filter fun x => !Nat.beq x a && !Nat.beq x c && !Nat.beq x e).filter fun x => !Nat.beq x u with hrem3
  rcases List.length_eq_three.mp hlen with ⟨x, y, z, hmatch⟩
  refine ⟨x, y, z, hmatch, ?_⟩
  intro w hw hwa hwc hwe hwu
  have hw_mem : w ∈ rem3 := by
    rw [hrem3, List.mem_filter, List.mem_filter]
    refine ⟨⟨mem_all7 hw, ?_⟩, (not_beq_eq_true_iff w u).mpr hwu⟩
    simp only [Bool.and_eq_true, not_beq_eq_true_iff]
    exact ⟨⟨hwa, hwc⟩, hwe⟩
  rw [hmatch] at hw_mem
  simpa using hw_mem

private lemma mem_enumEvenC3 {a c e g i k : Nat}
    (ha : a < 7) (hc : c < 7) (he : e < 7) (hg : g < 7) (hi : i < 7) (hk : k < 7)
    (hd : distinct6B a c e g i k = true)
    (hac : a < c) (hae : a < e) :
    (a, c, e, g, i, k, omit6 a c e g i k) ∈ enumEvenC3 := by
  have hu := sum_distinct6_lt7 ha hc he hg hi hk hd
  set u := omit6 a c e g i k
  rw [distinct6B_iff] at hd
  rcases hd with ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  obtain ⟨x, y, z, hrem, hmem3⟩ := rem3_eq_three ha hc he hu.1
    h01 h02 h12 hu.2.1 hu.2.2.1 hu.2.2.2.1
  have hg3 := hmem3 g hg h03.symm h13.symm h23.symm hu.2.2.2.2.1.symm
  have hi3 := hmem3 i hi h04.symm h14.symm h24.symm hu.2.2.2.2.2.1.symm
  have hk3 := hmem3 k hk h05.symm h15.symm h25.symm hu.2.2.2.2.2.2.1.symm
  have hperm : (g, i, k) ∈ perms3 x y z := perms3_mem hg3 hi3 hk3 h34 h35 h45
  unfold enumEvenC3 enumEvenForA enumEvenForAC
  rw [List.mem_flatMap]
  refine ⟨a, mem_all7 ha, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨c, List.mem_filter.mpr ⟨mem_all7 hc, (blt_eq_true_iff _ _).mpr hac⟩, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨e, List.mem_filter.mpr ⟨mem_all7 he, ?_⟩, ?_⟩
  · simp only [Bool.and_eq_true, blt_eq_true_iff, not_beq_eq_true_iff]
    exact ⟨hae, h12.symm⟩
  rw [List.mem_flatMap]
  refine ⟨u, List.mem_filter.mpr ⟨mem_all7 hu.1, ?_⟩, ?_⟩
  · simp only [Bool.and_eq_true, not_beq_eq_true_iff]
    exact ⟨⟨hu.2.1, hu.2.2.1⟩, hu.2.2.2.1⟩
  rw [hrem]
  exact List.mem_map.mpr ⟨(g, i, k), hperm, rfl⟩

/-- **Completeness of `enumCase1C3`**: every valid Case-1 order with `a < c ∧ a < e`
 appears in `enumCase1C3`. -/
theorem mem_enumCase1C3_of_valid (A : Order12) (hA : ValidOrder A)
    (hc1 : isCase1 A) (hac : A.a < A.c) (hae : A.a < A.e) :
    A ∈ enumCase1C3 := by
  have hst := validOrder_case1_structure A hA hc1
  unfold ValidOrder validOrderB at hA
  simp only [Bool.and_eq_true] at hA
  rcases hA with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlt, _⟩, _⟩, _⟩, hd4⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rw [allLt7_iff] at hlt
  rcases hlt with ⟨ha, _, hc, _, he, _, hg, _, hi, _, hk, _⟩
  have hd_even : distinct6B A.a A.c A.e A.g A.i A.k = true := distinct6B_evenReorder hd4
  set u := omit6 A.a A.c A.e A.g A.i A.k
  have heven := mem_enumEvenC3 ha hc he hg hi hk hd_even hac hae
  unfold enumCase1C3
  rw [List.mem_flatMap]
  refine ⟨(A.a, A.c, A.e, A.g, A.i, A.k, u), heven, ?_⟩
  rcases hst with ⟨hbdf, hh, hj, hl, hhj, hhl, hjl, hu_mem,
    hs0, hs2, hs7, hs1, hs5, hs8, hs3, hs4, hs6⟩
  unfold extendCase1
  dsimp only
  rw [List.mem_flatMap]
  refine ⟨(A.b, A.d, A.f), hbdf, ?_⟩
  have hh_in : A.h ∈ ([A.a, A.c, A.e, u] : List Nat).filter (fun h =>
      (Nat.blt A.d h == Nat.blt A.e A.g) &&
      (Nat.blt A.f h == Nat.blt A.e A.i) &&
      (Nat.blt A.b h == Nat.blt A.c A.i)) :=
    List.mem_filter.mpr ⟨hh, by simp [hs0, hs2, hs7]⟩
  have hj_in : A.j ∈ ([A.a, A.c, A.e, u] : List Nat).filter (fun j =>
      (Nat.blt j A.b == Nat.blt A.k A.a) &&
      (Nat.blt j A.f == Nat.blt A.i A.a) &&
      (Nat.blt A.d j == Nat.blt A.e A.k)) :=
    List.mem_filter.mpr ⟨hj, by simp [hs1, hs5, hs8]⟩
  have hl_in : A.l ∈ ([A.a, A.c, A.e, u] : List Nat).filter (fun l =>
      (Nat.blt l A.b == Nat.blt A.k A.c) &&
      (Nat.blt A.d l == Nat.blt A.c A.g) &&
      (Nat.blt A.f l == Nat.blt A.a A.g)) :=
    List.mem_filter.mpr ⟨hl, by simp [hs3, hs4, hs6]⟩
  have hne_h : (([A.a, A.c, A.e, u] : List Nat).filter (fun h =>
      (Nat.blt A.d h == Nat.blt A.e A.g) &&
      (Nat.blt A.f h == Nat.blt A.e A.i) &&
      (Nat.blt A.b h == Nat.blt A.c A.i))).isEmpty = false := by
    cases h : ([A.a, A.c, A.e, u] : List Nat).filter _
    · rw [h] at hh_in; cases hh_in
    · rfl
  have hne_j : (([A.a, A.c, A.e, u] : List Nat).filter (fun j =>
      (Nat.blt j A.b == Nat.blt A.k A.a) &&
      (Nat.blt j A.f == Nat.blt A.i A.a) &&
      (Nat.blt A.d j == Nat.blt A.e A.k))).isEmpty = false := by
    cases h : ([A.a, A.c, A.e, u] : List Nat).filter _
    · rw [h] at hj_in; cases hj_in
    · rfl
  have hne_l : (([A.a, A.c, A.e, u] : List Nat).filter (fun l =>
      (Nat.blt l A.b == Nat.blt A.k A.c) &&
      (Nat.blt A.d l == Nat.blt A.c A.g) &&
      (Nat.blt A.f l == Nat.blt A.a A.g))).isEmpty = false := by
    cases h : ([A.a, A.c, A.e, u] : List Nat).filter _
    · rw [h] at hl_in; cases hl_in
    · rfl
  rw [hne_h, if_neg (by decide), hne_j, if_neg (by decide), hne_l, if_neg (by decide)]
  rw [List.mem_flatMap]; refine ⟨A.h, hh_in, ?_⟩
  rw [List.mem_flatMap]; refine ⟨A.j, hj_in, ?_⟩
  have hne_jh : Nat.beq A.j A.h = false := (beq_eq_false_iff A.j A.h).mpr hhj.symm
  rw [hne_jh, if_neg (by decide)]
  rw [List.mem_flatMap]; refine ⟨A.l, hl_in, ?_⟩
  have hne_l' : (Nat.beq A.l A.h || Nat.beq A.l A.j) = false := by
    rw [(beq_eq_false_iff A.l A.h).mpr hhl.symm, (beq_eq_false_iff A.l A.j).mpr hjl.symm]; rfl
  rw [hne_l', if_neg (by decide)]
  have hu_b : (Nat.beq A.h u || Nat.beq A.j u || Nat.beq A.l u) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_mem
    rcases hu_mem with h | h | h
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
  rw [hu_b, if_pos rfl]
  cases A; simp

/-! ### Explicit 146 Canonical Representatives (Partitioned by `(a, c)`) + Fast Kernel Reduction -/

def canon_0_2 : List Order12 := [
  ⟨0,1,2,5,4,3,1,2,3,6,5,4⟩,
  ⟨0,3,2,5,6,1,3,0,1,4,5,6⟩,
  ⟨0,1,2,5,6,3,3,0,1,4,5,6⟩,
  ⟨0,1,2,5,6,3,5,0,1,4,3,6⟩,
  ⟨0,3,2,5,6,1,5,0,1,4,3,6⟩
]

def canon_0_3 : List Order12 := [
  ⟨0,1,3,5,4,2,1,0,2,6,5,3⟩,
  ⟨0,1,3,5,4,2,1,0,2,6,5,4⟩,
  ⟨0,2,3,5,4,1,1,0,2,6,5,3⟩,
  ⟨0,2,3,5,4,1,1,0,2,6,5,4⟩,
  ⟨0,2,3,5,4,1,2,0,1,6,5,3⟩,
  ⟨0,2,3,5,4,1,2,0,1,6,5,4⟩,
  ⟨0,1,3,5,4,2,2,0,1,6,5,3⟩,
  ⟨0,1,3,5,4,2,2,0,1,6,5,4⟩,
  ⟨0,1,3,5,6,2,1,0,2,3,5,4⟩,
  ⟨0,1,3,5,6,2,1,0,2,4,5,3⟩,
  ⟨0,2,3,5,6,1,1,0,2,3,5,4⟩,
  ⟨0,2,3,5,6,1,1,0,2,4,5,3⟩,
  ⟨0,2,3,5,6,1,2,0,1,3,5,4⟩,
  ⟨0,2,3,5,6,1,2,0,1,4,5,3⟩,
  ⟨0,1,3,5,6,2,2,0,1,3,5,4⟩,
  ⟨0,1,3,5,6,2,2,0,1,4,5,3⟩
]

def canon_0_4 : List Order12 := [
  ⟨0,3,4,5,2,1,1,2,3,6,5,4⟩,
  ⟨0,3,4,5,2,1,1,4,5,6,3,2⟩,
  ⟨0,3,4,5,2,1,3,6,5,4,1,2⟩,
  ⟨0,5,4,1,2,3,5,2,1,6,3,4⟩,
  ⟨0,1,4,5,3,2,1,0,2,6,5,4⟩,
  ⟨0,1,4,5,3,2,1,0,2,6,5,3⟩,
  ⟨0,2,4,5,3,1,1,0,2,6,5,4⟩,
  ⟨0,2,4,5,3,1,1,0,2,6,5,3⟩,
  ⟨0,2,4,5,3,1,2,0,1,6,5,4⟩,
  ⟨0,2,4,5,3,1,2,0,1,6,5,3⟩,
  ⟨0,1,4,5,3,2,2,0,1,6,5,4⟩,
  ⟨0,1,4,5,3,2,2,0,1,6,5,3⟩,
  ⟨0,3,4,6,5,1,1,4,6,5,3,2⟩,
  ⟨0,3,4,6,5,1,1,5,6,4,3,2⟩,
  ⟨0,3,4,6,5,1,3,4,6,5,1,2⟩,
  ⟨0,3,4,6,5,1,3,5,6,4,1,2⟩,
  ⟨0,1,4,5,6,2,1,0,2,4,5,3⟩,
  ⟨0,1,4,5,6,2,1,0,2,3,5,4⟩,
  ⟨0,2,4,5,6,1,1,0,2,4,5,3⟩,
  ⟨0,2,4,5,6,1,1,0,2,3,5,4⟩,
  ⟨0,2,4,5,6,1,2,0,1,4,5,3⟩,
  ⟨0,2,4,5,6,1,2,0,1,3,5,4⟩,
  ⟨0,1,4,5,6,2,2,0,1,4,5,3⟩,
  ⟨0,1,4,5,6,2,2,0,1,3,5,4⟩
]

def canon_0_5 : List Order12 := [
  ⟨0,3,5,6,4,1,1,5,6,4,3,2⟩,
  ⟨0,3,5,6,4,1,1,4,6,5,3,2⟩,
  ⟨0,3,5,6,4,1,3,5,6,4,1,2⟩,
  ⟨0,3,5,6,4,1,3,4,6,5,1,2⟩
]

def canon_0_6 : List Order12 := [
  ⟨0,4,6,5,2,1,1,2,4,6,5,3⟩,
  ⟨0,4,6,5,2,1,1,3,4,6,5,2⟩,
  ⟨0,5,6,4,2,1,1,2,4,6,5,3⟩,
  ⟨0,5,6,4,2,1,1,3,4,6,5,2⟩,
  ⟨0,5,6,4,2,1,1,2,5,6,4,3⟩,
  ⟨0,5,6,4,2,1,1,3,5,6,4,2⟩,
  ⟨0,4,6,5,2,1,1,2,5,6,4,3⟩,
  ⟨0,4,6,5,2,1,1,3,5,6,4,2⟩,
  ⟨0,4,6,5,3,1,1,3,4,6,5,2⟩,
  ⟨0,4,6,5,3,1,1,2,4,6,5,3⟩,
  ⟨0,5,6,4,3,1,1,3,4,6,5,2⟩,
  ⟨0,5,6,4,3,1,1,2,4,6,5,3⟩,
  ⟨0,5,6,4,3,1,1,3,5,6,4,2⟩,
  ⟨0,5,6,4,3,1,1,2,5,6,4,3⟩,
  ⟨0,4,6,5,3,1,1,3,5,6,4,2⟩,
  ⟨0,4,6,5,3,1,1,2,5,6,4,3⟩,
  ⟨0,3,6,5,4,1,1,0,3,6,5,2⟩,
  ⟨0,5,6,3,4,1,1,0,3,6,5,2⟩,
  ⟨0,3,6,5,4,1,3,0,1,6,5,2⟩,
  ⟨0,5,6,3,4,1,3,0,1,6,5,2⟩
]

def canon_1_2 : List Order12 := [
  ⟨1,0,2,6,4,3,0,4,6,5,3,1⟩,
  ⟨1,0,2,6,4,3,0,4,6,5,3,2⟩,
  ⟨1,0,2,6,4,3,0,5,6,4,3,1⟩,
  ⟨1,0,2,6,4,3,0,5,6,4,3,2⟩,
  ⟨1,0,2,3,4,5,0,1,3,6,5,2⟩,
  ⟨1,0,2,3,4,5,0,2,3,6,5,1⟩,
  ⟨1,0,2,5,4,3,0,1,3,6,5,2⟩,
  ⟨1,0,2,5,4,3,0,2,3,6,5,1⟩,
  ⟨1,0,2,6,5,3,0,5,6,4,3,1⟩,
  ⟨1,0,2,6,5,3,0,5,6,4,3,2⟩,
  ⟨1,0,2,6,5,3,0,4,6,5,3,1⟩,
  ⟨1,0,2,6,5,3,0,4,6,5,3,2⟩,
  ⟨1,0,2,5,6,3,0,1,3,4,5,2⟩,
  ⟨1,0,2,5,6,3,0,2,3,4,5,1⟩,
  ⟨1,0,2,5,6,3,0,1,5,4,3,2⟩,
  ⟨1,0,2,5,6,3,0,2,5,4,3,1⟩
]

def canon_1_4 : List Order12 := [
  ⟨1,6,4,3,2,0,6,4,3,1,0,5⟩,
  ⟨1,6,4,3,2,0,6,4,3,2,0,5⟩,
  ⟨1,6,4,3,2,0,6,5,3,1,0,4⟩,
  ⟨1,6,4,3,2,0,6,5,3,2,0,4⟩,
  ⟨1,3,4,5,2,0,3,6,5,1,0,2⟩,
  ⟨1,3,4,5,2,0,3,6,5,2,0,1⟩,
  ⟨1,5,4,3,2,0,3,6,5,1,0,2⟩,
  ⟨1,5,4,3,2,0,3,6,5,2,0,1⟩,
  ⟨1,3,4,6,5,0,3,4,6,1,0,2⟩,
  ⟨1,3,4,6,5,0,3,4,6,2,0,1⟩,
  ⟨1,3,4,6,5,0,3,5,6,1,0,2⟩,
  ⟨1,3,4,6,5,0,3,5,6,2,0,1⟩
]

def canon_1_5 : List Order12 := [
  ⟨1,6,5,3,2,0,6,5,3,1,0,4⟩,
  ⟨1,6,5,3,2,0,6,5,3,2,0,4⟩,
  ⟨1,6,5,3,2,0,6,4,3,1,0,5⟩,
  ⟨1,6,5,3,2,0,6,4,3,2,0,5⟩,
  ⟨1,3,5,6,4,0,3,5,6,1,0,2⟩,
  ⟨1,3,5,6,4,0,3,5,6,2,0,1⟩,
  ⟨1,3,5,6,4,0,3,4,6,1,0,2⟩,
  ⟨1,3,5,6,4,0,3,4,6,2,0,1⟩
]

def canon_1_6 : List Order12 := [
  ⟨1,5,6,3,2,0,3,4,5,1,0,2⟩,
  ⟨1,5,6,3,2,0,3,4,5,2,0,1⟩,
  ⟨1,5,6,3,2,0,5,4,3,1,0,2⟩,
  ⟨1,5,6,3,2,0,5,4,3,2,0,1⟩
]

def canon_2_3 : List Order12 := [
  ⟨2,1,3,4,6,5,4,0,1,2,5,6⟩,
  ⟨2,1,3,4,6,5,4,0,1,3,5,6⟩,
  ⟨2,1,3,5,6,4,4,0,1,2,5,6⟩,
  ⟨2,1,3,5,6,4,4,0,1,3,5,6⟩,
  ⟨2,1,3,5,6,4,5,0,1,2,4,6⟩,
  ⟨2,1,3,5,6,4,5,0,1,3,4,6⟩,
  ⟨2,1,3,4,6,5,5,0,1,2,4,6⟩,
  ⟨2,1,3,4,6,5,5,0,1,3,4,6⟩
]

def canon_2_4 : List Order12 := [
  ⟨2,1,4,6,5,3,1,4,6,5,3,0⟩,
  ⟨2,1,4,6,5,3,1,5,6,4,3,0⟩,
  ⟨2,3,4,6,5,1,1,4,6,5,3,0⟩,
  ⟨2,3,4,6,5,1,1,5,6,4,3,0⟩,
  ⟨2,3,4,6,5,0,3,4,6,2,0,1⟩,
  ⟨2,3,4,6,5,0,3,4,6,1,0,2⟩,
  ⟨2,3,4,6,5,0,3,5,6,2,0,1⟩,
  ⟨2,3,4,6,5,0,3,5,6,1,0,2⟩,
  ⟨2,1,4,5,6,3,1,0,3,4,5,2⟩,
  ⟨2,1,4,5,6,3,1,2,5,4,3,0⟩,
  ⟨2,1,4,5,6,3,3,0,1,2,5,4⟩,
  ⟨2,5,4,3,6,1,5,0,3,2,1,4⟩
]

def canon_2_5 : List Order12 := [
  ⟨2,1,5,6,4,3,1,5,6,4,3,0⟩,
  ⟨2,1,5,6,4,3,1,4,6,5,3,0⟩,
  ⟨2,3,5,6,4,1,1,5,6,4,3,0⟩,
  ⟨2,3,5,6,4,1,1,4,6,5,3,0⟩,
  ⟨2,3,5,6,4,0,3,5,6,2,0,1⟩,
  ⟨2,3,5,6,4,0,3,5,6,1,0,2⟩,
  ⟨2,3,5,6,4,0,3,4,6,2,0,1⟩,
  ⟨2,3,5,6,4,0,3,4,6,1,0,2⟩
]

def canon_2_6 : List Order12 := [
  ⟨2,4,6,5,3,1,1,2,4,6,5,0⟩,
  ⟨2,4,6,5,3,1,1,3,4,6,5,0⟩,
  ⟨2,5,6,4,3,1,1,2,4,6,5,0⟩,
  ⟨2,5,6,4,3,1,1,3,4,6,5,0⟩,
  ⟨2,5,6,4,3,1,1,2,5,6,4,0⟩,
  ⟨2,5,6,4,3,1,1,3,5,6,4,0⟩,
  ⟨2,4,6,5,3,1,1,2,5,6,4,0⟩,
  ⟨2,4,6,5,3,1,1,3,5,6,4,0⟩,
  ⟨2,3,6,5,4,1,1,2,5,4,3,0⟩
]

def canonicalA0 : List Order12 :=
  canon_0_2 ++ canon_0_3 ++ canon_0_4 ++ canon_0_5 ++ canon_0_6

def canonicalA1 : List Order12 :=
  canon_1_2 ++ canon_1_4 ++ canon_1_5 ++ canon_1_6

def canonicalA2 : List Order12 :=
  canon_2_3 ++ canon_2_4 ++ canon_2_5 ++ canon_2_6

def canonical146 : List Order12 :=
  canonicalA0 ++ canonicalA1 ++ canonicalA2

section KernelReduction
set_option maxRecDepth 4000

private lemma list_flatMap_flatMap {α β γ} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private lemma enumAC_0_1 : enumCase1ForAC 0 1 = [] := rfl
private lemma enumAC_0_2 : enumCase1ForAC 0 2 = canon_0_2 := rfl
private lemma enumAC_0_3 : enumCase1ForAC 0 3 = canon_0_3 := rfl
private lemma enumAC_0_4 : enumCase1ForAC 0 4 = canon_0_4 := rfl
private lemma enumAC_0_5 : enumCase1ForAC 0 5 = canon_0_5 := rfl
private lemma enumAC_0_6 : enumCase1ForAC 0 6 = canon_0_6 := rfl

private lemma enumAC_1_2 : enumCase1ForAC 1 2 = canon_1_2 := rfl
private lemma enumAC_1_3 : enumCase1ForAC 1 3 = [] := rfl
private lemma enumAC_1_4 : enumCase1ForAC 1 4 = canon_1_4 := rfl
private lemma enumAC_1_5 : enumCase1ForAC 1 5 = canon_1_5 := rfl
private lemma enumAC_1_6 : enumCase1ForAC 1 6 = canon_1_6 := rfl

private lemma enumAC_2_3 : enumCase1ForAC 2 3 = canon_2_3 := rfl
private lemma enumAC_2_4 : enumCase1ForAC 2 4 = canon_2_4 := rfl
private lemma enumAC_2_5 : enumCase1ForAC 2 5 = canon_2_5 := rfl
private lemma enumAC_2_6 : enumCase1ForAC 2 6 = canon_2_6 := rfl

private lemma enumAC_3_4 : enumCase1ForAC 3 4 = [] := rfl
private lemma enumAC_3_5 : enumCase1ForAC 3 5 = [] := rfl
private lemma enumAC_3_6 : enumCase1ForAC 3 6 = [] := rfl
private lemma enumAC_4_5 : enumCase1ForAC 4 5 = [] := rfl
private lemma enumAC_4_6 : enumCase1ForAC 4 6 = [] := rfl
private lemma enumAC_5_6 : enumCase1ForAC 5 6 = [] := rfl

private lemma enumCase1ForA_0 : enumCase1ForA 0 = canonicalA0 := by
  unfold enumCase1ForA enumEvenForA
  rw [list_flatMap_flatMap]
  change ([1, 2, 3, 4, 5, 6] : List Nat).flatMap (enumCase1ForAC 0) = canonicalA0
  simp only [List.flatMap_cons, List.flatMap_nil,
    enumAC_0_1, enumAC_0_2, enumAC_0_3, enumAC_0_4, enumAC_0_5, enumAC_0_6,
    List.nil_append, List.append_nil, canonicalA0, List.append_assoc]

private lemma enumCase1ForA_1 : enumCase1ForA 1 = canonicalA1 := by
  unfold enumCase1ForA enumEvenForA
  rw [list_flatMap_flatMap]
  change ([2, 3, 4, 5, 6] : List Nat).flatMap (enumCase1ForAC 1) = canonicalA1
  simp only [List.flatMap_cons, List.flatMap_nil,
    enumAC_1_2, enumAC_1_3, enumAC_1_4, enumAC_1_5, enumAC_1_6,
    List.nil_append, List.append_nil, canonicalA1, List.append_assoc]

private lemma enumCase1ForA_2 : enumCase1ForA 2 = canonicalA2 := by
  unfold enumCase1ForA enumEvenForA
  rw [list_flatMap_flatMap]
  change ([3, 4, 5, 6] : List Nat).flatMap (enumCase1ForAC 2) = canonicalA2
  simp only [List.flatMap_cons, List.flatMap_nil,
    enumAC_2_3, enumAC_2_4, enumAC_2_5, enumAC_2_6,
    List.append_nil, canonicalA2, List.append_assoc]

private lemma enumCase1ForA_3 : enumCase1ForA 3 = [] := by
  unfold enumCase1ForA enumEvenForA
  rw [list_flatMap_flatMap]
  change ([4, 5, 6] : List Nat).flatMap (enumCase1ForAC 3) = []
  simp only [List.flatMap_cons, List.flatMap_nil,
    enumAC_3_4, enumAC_3_5, enumAC_3_6, List.nil_append]

private lemma enumCase1ForA_4 : enumCase1ForA 4 = [] := by
  unfold enumCase1ForA enumEvenForA
  rw [list_flatMap_flatMap]
  change ([5, 6] : List Nat).flatMap (enumCase1ForAC 4) = []
  simp only [List.flatMap_cons, List.flatMap_nil,
    enumAC_4_5, enumAC_4_6, List.nil_append]

private lemma enumCase1ForA_5 : enumCase1ForA 5 = [] := by
  unfold enumCase1ForA enumEvenForA
  rw [list_flatMap_flatMap]
  change ([6] : List Nat).flatMap (enumCase1ForAC 5) = []
  simp only [List.flatMap_cons, List.flatMap_nil, enumAC_5_6, List.nil_append]

private lemma enumCase1ForA_6 : enumCase1ForA 6 = [] := rfl

private def keyOrder (A : Order12) : Nat :=
  A.a + 7 * (A.b + 7 * (A.c + 7 * (A.d + 7 * (A.e + 7 * (A.f + 7 *
    (A.g + 7 * (A.h + 7 * (A.i + 7 * (A.j + 7 * (A.k + 7 * A.l))))))))))

private def nodupNatB : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !Nat.beq x y) && nodupNatB xs

private lemma nodupNatB_sound : ∀ l : List Nat, nodupNatB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupNatB, Bool.and_eq_true] at h
    rw [List.nodup_cons]
    refine ⟨?_, nodupNatB_sound xs h.2⟩
    intro hmem
    have hne := List.all_eq_true.mp h.1 x hmem
    exact (not_beq_eq_true_iff x x).mp hne rfl

private lemma nodup_of_key (l : List Order12) (h : nodupNatB (l.map keyOrder) = true) :
    l.Nodup :=
  List.Nodup.of_map keyOrder (nodupNatB_sound _ h)

private lemma nodup_bucket_append {l₁ l₂ : List Order12}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hc : ∃ p : Order12 → Nat,
      (∀ x ∈ l₁, ∀ y ∈ l₂, p x ≠ p y)) :
    (l₁ ++ l₂).Nodup := by
  rw [List.nodup_append]
  rcases hc with ⟨p, hp⟩
  exact ⟨h1, h2, fun x hx y hy hxy => hp x hx y hy (congrArg p hxy)⟩

private lemma nodup_0_2 : canon_0_2.Nodup := nodup_of_key _ rfl
private lemma nodup_0_3 : canon_0_3.Nodup := nodup_of_key _ rfl
private lemma nodup_0_4 : canon_0_4.Nodup := nodup_of_key _ rfl
private lemma nodup_0_5 : canon_0_5.Nodup := nodup_of_key _ rfl
private lemma nodup_0_6 : canon_0_6.Nodup := nodup_of_key _ rfl
private lemma nodup_1_2 : canon_1_2.Nodup := nodup_of_key _ rfl
private lemma nodup_1_4 : canon_1_4.Nodup := nodup_of_key _ rfl
private lemma nodup_1_5 : canon_1_5.Nodup := nodup_of_key _ rfl
private lemma nodup_1_6 : canon_1_6.Nodup := nodup_of_key _ rfl
private lemma nodup_2_3 : canon_2_3.Nodup := nodup_of_key _ rfl
private lemma nodup_2_4 : canon_2_4.Nodup := nodup_of_key _ rfl
private lemma nodup_2_5 : canon_2_5.Nodup := nodup_of_key _ rfl
private lemma nodup_2_6 : canon_2_6.Nodup := nodup_of_key _ rfl

private lemma all_c_eq (l : List Order12) (v : Nat) (h : l.all (fun A => Nat.beq A.c v) = true) :
    ∀ x ∈ l, x.c = v := fun x hx => (beq_eq_true_iff x.c v).mp (List.all_eq_true.mp h x hx)

private lemma all_a_eq (l : List Order12) (v : Nat) (h : l.all (fun A => Nat.beq A.a v) = true) :
    ∀ x ∈ l, x.a = v := fun x hx => (beq_eq_true_iff x.a v).mp (List.all_eq_true.mp h x hx)

private lemma canonicalA0_nodup : canonicalA0.Nodup := by
  have hc2 := all_c_eq canon_0_2 2 rfl
  have hc3 := all_c_eq canon_0_3 3 rfl
  have hc4 := all_c_eq canon_0_4 4 rfl
  have hc5 := all_c_eq canon_0_5 5 rfl
  have hc6 := all_c_eq canon_0_6 6 rfl
  unfold canonicalA0
  refine nodup_bucket_append (nodup_bucket_append (nodup_bucket_append (nodup_bucket_append
    nodup_0_2 nodup_0_3 ⟨Order12.c, fun x hx y hy => by rw [hc2 x hx, hc3 y hy]; decide⟩)
    nodup_0_4 ⟨Order12.c, fun x hx y hy => by
      rcases List.mem_append.mp hx with hx | hx
      · rw [hc2 x hx, hc4 y hy]; decide
      · rw [hc3 x hx, hc4 y hy]; decide⟩)
    nodup_0_5 ⟨Order12.c, fun x hx y hy => by
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · rw [hc2 x hx, hc5 y hy]; decide
        · rw [hc3 x hx, hc5 y hy]; decide
      · rw [hc4 x hx, hc5 y hy]; decide⟩)
    nodup_0_6 ⟨Order12.c, fun x hx y hy => by
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · rw [hc2 x hx, hc6 y hy]; decide
          · rw [hc3 x hx, hc6 y hy]; decide
        · rw [hc4 x hx, hc6 y hy]; decide
      · rw [hc5 x hx, hc6 y hy]; decide⟩

private lemma canonicalA1_nodup : canonicalA1.Nodup := by
  have hc2 := all_c_eq canon_1_2 2 rfl
  have hc4 := all_c_eq canon_1_4 4 rfl
  have hc5 := all_c_eq canon_1_5 5 rfl
  have hc6 := all_c_eq canon_1_6 6 rfl
  unfold canonicalA1
  refine nodup_bucket_append (nodup_bucket_append (nodup_bucket_append
    nodup_1_2 nodup_1_4 ⟨Order12.c, fun x hx y hy => by rw [hc2 x hx, hc4 y hy]; decide⟩)
    nodup_1_5 ⟨Order12.c, fun x hx y hy => by
      rcases List.mem_append.mp hx with hx | hx
      · rw [hc2 x hx, hc5 y hy]; decide
      · rw [hc4 x hx, hc5 y hy]; decide⟩)
    nodup_1_6 ⟨Order12.c, fun x hx y hy => by
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · rw [hc2 x hx, hc6 y hy]; decide
        · rw [hc4 x hx, hc6 y hy]; decide
      · rw [hc5 x hx, hc6 y hy]; decide⟩

private lemma canonicalA2_nodup : canonicalA2.Nodup := by
  have hc3 := all_c_eq canon_2_3 3 rfl
  have hc4 := all_c_eq canon_2_4 4 rfl
  have hc5 := all_c_eq canon_2_5 5 rfl
  have hc6 := all_c_eq canon_2_6 6 rfl
  unfold canonicalA2
  refine nodup_bucket_append (nodup_bucket_append (nodup_bucket_append
    nodup_2_3 nodup_2_4 ⟨Order12.c, fun x hx y hy => by rw [hc3 x hx, hc4 y hy]; decide⟩)
    nodup_2_5 ⟨Order12.c, fun x hx y hy => by
      rcases List.mem_append.mp hx with hx | hx
      · rw [hc3 x hx, hc5 y hy]; decide
      · rw [hc4 x hx, hc5 y hy]; decide⟩)
    nodup_2_6 ⟨Order12.c, fun x hx y hy => by
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · rw [hc3 x hx, hc6 y hy]; decide
        · rw [hc4 x hx, hc6 y hy]; decide
      · rw [hc5 x hx, hc6 y hy]; decide⟩

private lemma canonical146_nodup : canonical146.Nodup := by
  have ha0 := all_a_eq canonicalA0 0 rfl
  have ha1 := all_a_eq canonicalA1 1 rfl
  have ha2 := all_a_eq canonicalA2 2 rfl
  unfold canonical146
  refine nodup_bucket_append (nodup_bucket_append
    canonicalA0_nodup canonicalA1_nodup
    ⟨Order12.a, fun x hx y hy => by rw [ha0 x hx, ha1 y hy]; decide⟩)
    canonicalA2_nodup ⟨Order12.a, fun x hx y hy => by
      rcases List.mem_append.mp hx with hx | hx
      · rw [ha0 x hx, ha2 y hy]; decide
      · rw [ha1 x hx, ha2 y hy]; decide⟩

/-- Single-pass kernel identity: `enumCase1C3 = canonical146`. -/
theorem enumCase1C3_eq_canonical146 : enumCase1C3 = canonical146 := by
  unfold enumCase1C3 enumEvenC3
  rw [list_flatMap_flatMap]
  change ([0, 1, 2, 3, 4, 5, 6] : List Nat).flatMap enumCase1ForA = canonical146
  simp only [List.flatMap_cons, List.flatMap_nil,
    enumCase1ForA_0, enumCase1ForA_1, enumCase1ForA_2,
    enumCase1ForA_3, enumCase1ForA_4, enumCase1ForA_5, enumCase1ForA_6,
    List.append_nil, canonical146, List.append_assoc]

/-- Exact count of canonical Case-1 C3-representatives: `146`. -/
theorem enumCase1C3_length : enumCase1C3.length = 146 := by
  rw [enumCase1C3_eq_canonical146]; rfl

/-- All 146 canonical representatives are valid, satisfy Case 1, and satisfy `a < c ∧ a < e`. -/
theorem enumCase1C3_all_valid :
    enumCase1C3.all (fun A =>
      validOrderB A &&
      (let u := omit6 A.a A.c A.e A.g A.i A.k
       Nat.beq u A.h || Nat.beq u A.j || Nat.beq u A.l) &&
      (Nat.blt A.a A.c && Nat.blt A.a A.e)) = true := by
  rw [enumCase1C3_eq_canonical146]; rfl

/-- All 146 canonical representatives are pairwise distinct. -/
theorem enumCase1C3_nodup : enumCase1C3.Nodup := by
  rw [enumCase1C3_eq_canonical146]
  exact canonical146_nodup

/-- Exact boundary-pair split on the 146 canonical Case-1 C3-representatives:
 `122` both, `12` Z-only, `12` X-only, `0` neither! -/
theorem enumCase1C3_bdy_counts :
    (enumCase1C3.filter (fun A => hasBdyZ A && hasBdyX A)).length = 122 ∧
    (enumCase1C3.filter (fun A => hasBdyZ A && !hasBdyX A)).length = 12 ∧
    (enumCase1C3.filter (fun A => !hasBdyZ A && hasBdyX A)).length = 12 ∧
    (enumCase1C3.filter (fun A => !hasBdyZ A && !hasBdyX A)).length = 0 := by
  rw [enumCase1C3_eq_canonical146]
  exact ⟨rfl, rfl, rfl, rfl⟩

end KernelReduction

/-! ### Full 876-Schedule Family Theorems (Exact Counts, Completeness, & Universal Boundary Hook) -/

/-- **Main Enumeration Theorem (`mem_allValidOrders_iff`)**:
 `A ∈ allValidOrders ↔ ValidOrder A`. -/
theorem mem_allValidOrders_iff (A : Order12) : A ∈ allValidOrders ↔ ValidOrder A := by
  constructor
  · intro hmem
    unfold allValidOrders c3Reps at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨B, hB, hrot⟩ := hmem
    have hB_valid : ValidOrder B := by
      rcases List.mem_append.mp hB with h1 | h2
      · have hall := List.all_eq_true.mp enumCase1C3_all_valid B h1
        simp only [Bool.and_eq_true] at hall
        exact hall.1.1
      · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp h2
        have hall := List.all_eq_true.mp enumCase1C3_all_valid C hC
        simp only [Bool.and_eq_true] at hall
        exact (validOrder_swapXZ C).mpr hall.1.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrot
    rcases hrot with rfl | rfl | rfl
    · exact hB_valid
    · exact (validOrder_rotC3 B).mpr hB_valid
    · exact (validOrder_rotC3 (rotC3 B)).mpr ((validOrder_rotC3 B).mpr hB_valid)
  · intro hA
    have hcanon : ∀ X : Order12, ValidOrder X → isCase1 X →
        ∃ B ∈ enumCase1C3, X ∈ [B, rotC3 B, rotC3 (rotC3 B)] := by
      intro X hX hc1
      have hne : X.a ≠ X.c ∧ X.a ≠ X.e ∧ X.c ≠ X.e := by
        unfold ValidOrder validOrderB at hX
        simp only [Bool.and_eq_true] at hX
        have hd4 := hX.1.1.1.1.1.1.1.1.1.1.1.2
        rw [distinct6B_iff] at hd4
        rcases hd4 with ⟨_, hea, _, hec, _, _, _, _, _, _, hac, _, _, _, _⟩
        exact ⟨hac, hea.symm, hec.symm⟩
      have hrot_c1 : ∀ Y : Order12, isCase1 (rotC3 Y) ↔ isCase1 Y := by
        intro Y
        unfold isCase1 rotC3 omit6
        dsimp only
        have hsum : Y.c + Y.e + Y.a + Y.i + Y.k + Y.g = Y.a + Y.c + Y.e + Y.g + Y.i + Y.k := by omega
        rw [hsum]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        tauto
      by_cases h1 : X.a < X.c ∧ X.a < X.e
      · exact ⟨X, mem_enumCase1C3_of_valid X hX hc1 h1.1 h1.2, by simp⟩
      · by_cases h2 : X.c < X.e ∧ X.c < X.a
        · have hR := (validOrder_rotC3 X).mpr hX
          have hc1R := (hrot_c1 X).mpr hc1
          refine ⟨rotC3 X, mem_enumCase1C3_of_valid (rotC3 X) hR hc1R h2.1 h2.2, ?_⟩
          simp [rotC3_three]
        · have h3 : X.e < X.a ∧ X.e < X.c := by omega
          have hRR := (validOrder_rotC3 (rotC3 X)).mpr ((validOrder_rotC3 X).mpr hX)
          have hc1RR := (hrot_c1 (rotC3 X)).mpr ((hrot_c1 X).mpr hc1)
          refine ⟨rotC3 (rotC3 X), mem_enumCase1C3_of_valid (rotC3 (rotC3 X)) hRR hc1RR h3.1 h3.2, ?_⟩
          simp [rotC3_three]
    unfold allValidOrders c3Reps
    rw [List.mem_flatMap]
    rcases validOrder_case1_xor A hA with ⟨hc1, _⟩ | ⟨_, hc1s⟩
    · obtain ⟨B, hB, hmem⟩ := hcanon A hA hc1
      exact ⟨B, List.mem_append_left _ hB, hmem⟩
    · obtain ⟨B, hB, hmem⟩ := hcanon (swapXZ A) ((validOrder_swapXZ A).mpr hA) hc1s
      refine ⟨swapXZ B, List.mem_append_right _ (List.mem_map.mpr ⟨B, hB, rfl⟩), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
      rcases hmem with h | h | h
      · left; rw [← swapXZ_invol A, h]
      · right; left; rw [← swapXZ_invol A, h, rotC3_swapXZ]
      · right; right; rw [← swapXZ_invol A, h, rotC3_swapXZ, rotC3_swapXZ]

/-- Exact size of the C3-orbit quotient: `292`. -/
theorem c3Reps_length : c3Reps.length = 292 := by
  simp [c3Reps, enumCase1C3_length]

/-- Exact size of the full uniform color-code family: `876`. -/
theorem allValidOrders_length : allValidOrders.length = 876 := by
  unfold allValidOrders
  rw [List.length_flatMap]
  have h3 : ∀ xs : List Order12,
      (xs.map (fun A => [A, rotC3 A, rotC3 (rotC3 A)].length)).sum = 3 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons _ xs ih => simp [List.map_cons, List.sum_cons]; omega
  rw [h3 c3Reps, c3Reps_length]

/-- All 876 schedules in `allValidOrders` are pairwise distinct. -/
theorem allValidOrders_nodup : allValidOrders.Nodup := by
  have h146 := enumCase1C3_all_valid
  have hcase1_of_mem : ∀ B ∈ enumCase1C3, ValidOrder B ∧ isCase1 B ∧ B.a < B.c ∧ B.a < B.e := by
    intro B hB
    have h := List.all_eq_true.mp h146 B hB
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_eq_true_iff, blt_eq_true_iff] at h
    refine ⟨h.1.1, ?_, h.2.1, h.2.2⟩
    unfold isCase1
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases h.1.2 with (heq | heq) | heq
    · exact Or.inl heq
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr heq)
  have hswap_inj : Function.Injective swapXZ := fun x y h => by
    have := congrArg swapXZ h; rwa [swapXZ_invol, swapXZ_invol] at this
  have hrot_inj : Function.Injective rotC3 := fun x y h => by
    have := congrArg (fun z => rotC3 (rotC3 z)) h
    rwa [rotC3_three, rotC3_three] at this
  have hc3_nd : c3Reps.Nodup := by
    unfold c3Reps
    rw [List.nodup_append]
    refine ⟨enumCase1C3_nodup, enumCase1C3_nodup.map hswap_inj, ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hy
    have h1 := hcase1_of_mem (swapXZ B) hx
    have h2 := hcase1_of_mem B hB
    rcases validOrder_case1_xor B h2.1 with ⟨_, hnot⟩ | ⟨hnot, _⟩
    · exact hnot h1.2.1
    · exact hnot h2.2.1
  have horb_nd : ∀ B ∈ c3Reps, ([B, rotC3 B, rotC3 (rotC3 B)] : List Order12).Nodup := by
    intro B hB
    have hne_ac : B.a ≠ B.c ∧ B.a ≠ B.e ∧ B.c ≠ B.e := by
      have hBv : ValidOrder B := by
        rcases List.mem_append.mp hB with h1 | h2
        · exact (hcase1_of_mem B h1).1
        · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp h2
          exact (validOrder_swapXZ C).mpr (hcase1_of_mem C hC).1
      unfold ValidOrder validOrderB at hBv
      simp only [Bool.and_eq_true] at hBv
      have hd4 := hBv.1.1.1.1.1.1.1.1.1.1.1.2
      rw [distinct6B_iff] at hd4
      rcases hd4 with ⟨_, hea, _, hec, _, _, _, _, _, _, hac, _, _, _, _⟩
      exact ⟨hac, hea.symm, hec.symm⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
               and_true, not_or, not_false_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h; have := congrArg Order12.a h; dsimp [rotC3] at this; exact hne_ac.1 this
    · intro h; have := congrArg Order12.a h; dsimp [rotC3] at this; exact hne_ac.2.1 this
    · intro h; have := congrArg Order12.a h; dsimp [rotC3] at this; exact hne_ac.2.2 this
  have hrot_c1 : ∀ Y : Order12, isCase1 (rotC3 Y) ↔ isCase1 Y := by
    intro Y; unfold isCase1 rotC3 omit6; dsimp only
    have hsum : Y.c + Y.e + Y.a + Y.i + Y.k + Y.g = Y.a + Y.c + Y.e + Y.g + Y.i + Y.k := by omega
    rw [hsum]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor <;> (rintro (heq | heq | heq) <;> simp [heq])
  have horb_disj : ∀ B₁ ∈ c3Reps, ∀ B₂ ∈ c3Reps, B₁ ≠ B₂ →
      ∀ x ∈ [B₁, rotC3 B₁, rotC3 (rotC3 B₁)], x ∉ [B₂, rotC3 B₂, rotC3 (rotC3 B₂)] := by
    intro B₁ hB₁ B₂ hB₂ hne x hx1 hx2
    have hcanon_eq : ∀ C₁ C₂ : Order12,
        (C₁.a < C₁.c ∧ C₁.a < C₁.e) → (C₂.a < C₂.c ∧ C₂.a < C₂.e) →
        C₂ ∈ [C₁, rotC3 C₁, rotC3 (rotC3 C₁)] → C₁ = C₂ := by
      intro C₁ C₂ h1 h2 hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · rfl
      · dsimp [rotC3] at h2; omega
      · dsimp [rotC3] at h2; omega
    have hin_orb : B₂ ∈ [B₁, rotC3 B₁, rotC3 (rotC3 B₁)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2 ⊢
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
      · exact Or.inl h.symm
      · right; right; rw [← rotC3_three B₂]; exact congrArg (fun z => rotC3 (rotC3 z)) h.symm
      · right; left; rw [← rotC3_three B₂]; exact congrArg rotC3 h.symm
      · right; left; exact h.symm
      · left; exact hrot_inj h.symm
      · right; right
        have h' : rotC3 B₂ = B₁ := hrot_inj h.symm
        rw [← rotC3_three B₂]; exact congrArg (fun z => rotC3 (rotC3 z)) h'
      · right; right; exact h.symm
      · right; left; exact hrot_inj h.symm
      · left; exact hrot_inj (hrot_inj h.symm)
    rcases List.mem_append.mp hB₁ with h1 | h1 <;> rcases List.mem_append.mp hB₂ with h2 | h2
    · exact hne (hcanon_eq B₁ B₂ (hcase1_of_mem B₁ h1).2.2 (hcase1_of_mem B₂ h2).2.2 hin_orb)
    · obtain ⟨C₂, hC₂, rfl⟩ := List.mem_map.mp h2
      have hc1_B1 := (hcase1_of_mem B₁ h1).2.1
      have hc1_B2 : isCase1 (swapXZ C₂) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hin_orb
        rcases hin_orb with h | h | h
        · rwa [h]
        · rw [h]; exact (hrot_c1 B₁).mpr hc1_B1
        · rw [h]; exact (hrot_c1 (rotC3 B₁)).mpr ((hrot_c1 B₁).mpr hc1_B1)
      have hC2_v := hcase1_of_mem C₂ hC₂
      rcases validOrder_case1_xor C₂ hC2_v.1 with ⟨_, hnot⟩ | ⟨hnot, _⟩
      · exact hnot hc1_B2
      · exact hnot hC2_v.2.1
    · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp h1
      have hc1_B2 := (hcase1_of_mem B₂ h2).2.1
      have hc1_sC1 : isCase1 (swapXZ C₁) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hin_orb
        rcases hin_orb with h | h | h
        · rwa [← h]
        · rw [h] at hc1_B2; exact (hrot_c1 _).mp hc1_B2
        · rw [h] at hc1_B2; exact (hrot_c1 _).mp ((hrot_c1 _).mp hc1_B2)
      have hC1_v := hcase1_of_mem C₁ hC₁
      rcases validOrder_case1_xor C₁ hC1_v.1 with ⟨_, hnot⟩ | ⟨hnot, _⟩
      · exact hnot hc1_sC1
      · exact hnot hC1_v.2.1
    · obtain ⟨C₁, hC₁, rfl⟩ := List.mem_map.mp h1
      obtain ⟨C₂, hC₂, rfl⟩ := List.mem_map.mp h2
      have hin' : C₂ ∈ [C₁, rotC3 C₁, rotC3 (rotC3 C₁)] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hin_orb ⊢
        rcases hin_orb with h | h | h
        · left; exact hswap_inj h
        · right; left; rw [rotC3_swapXZ] at h; exact hswap_inj h
        · right; right; rw [rotC3_swapXZ, rotC3_swapXZ] at h; exact hswap_inj h
      exact hne (congrArg swapXZ (hcanon_eq C₁ C₂ (hcase1_of_mem C₁ hC₁).2.2 (hcase1_of_mem C₂ hC₂).2.2 hin'))
  unfold allValidOrders
  rw [List.nodup_flatMap]
  refine ⟨horb_nd, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hne : c3Reps[i] ≠ c3Reps[j] := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hc3_nd
    have hfin : (⟨i, hi⟩ : Fin c3Reps.length) = ⟨j, hj⟩ := hinj heq
    have hval : i = j := congrArg Fin.val hfin
    omega
  exact fun x hx1 hx2 => horb_disj c3Reps[i] (List.getElem_mem hi) c3Reps[j] (List.getElem_mem hj) hne x hx1 hx2

/-- **Exact Boundary-Pair Distribution Theorem across ALL 876 Schedules**:
 - `732` schedules have a valid weight-2 boundary-hook pair in BOTH sectors,
 - `72` in Z-check (mem-X) only,
 - `72` in X-check (mem-Z) only,
 - `0` in neither! -/
theorem allValidOrders_bdy_counts :
    (allValidOrders.filter (fun A => hasBdyZ A && hasBdyX A)).length = 732 ∧
    (allValidOrders.filter (fun A => hasBdyZ A && !hasBdyX A)).length = 72 ∧
    (allValidOrders.filter (fun A => !hasBdyZ A && hasBdyX A)).length = 72 ∧
    (allValidOrders.filter (fun A => !hasBdyZ A && !hasBdyX A)).length = 0 := by
  have hfilt_rot : ∀ (p : Order12 → Bool),
      (∀ X, p (rotC3 X) = p X) →
      (allValidOrders.filter p).length = 3 * (c3Reps.filter p).length := by
    intro p hp
    unfold allValidOrders
    rw [List.filter_flatMap, List.length_flatMap]
    suffices ∀ xs : List Order12,
        (xs.map (fun x => ([x, rotC3 x, rotC3 (rotC3 x)].filter p).length)).sum =
        3 * (xs.filter p).length by
      exact this c3Reps
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, ih]
      have hx1 : ([x, rotC3 x, rotC3 (rotC3 x)].filter p).length = if p x = true then 3 else 0 := by
        simp only [List.filter_cons, List.filter_nil, hp]
        cases p x <;> rfl
      rw [hx1, List.filter_cons]
      cases p x
      · simp
      · simp; omega
  have h1 := hfilt_rot (fun A => hasBdyZ A && hasBdyX A) (fun X => by simp [hasBdyZ_rotC3, hasBdyX_rotC3])
  have h2 := hfilt_rot (fun A => hasBdyZ A && !hasBdyX A) (fun X => by simp [hasBdyZ_rotC3, hasBdyX_rotC3])
  have h3 := hfilt_rot (fun A => !hasBdyZ A && hasBdyX A) (fun X => by simp [hasBdyZ_rotC3, hasBdyX_rotC3])
  have h4 := hfilt_rot (fun A => !hasBdyZ A && !hasBdyX A) (fun X => by simp [hasBdyZ_rotC3, hasBdyX_rotC3])
  rcases enumCase1C3_bdy_counts with ⟨c122, c12a, c12b, c0⟩
  have hswap_filter : ∀ (p q : Order12 → Bool),
      (∀ X, p (swapXZ X) = q X) →
      ((enumCase1C3.map swapXZ).filter p).length = (enumCase1C3.filter q).length := by
    intro p q hpq
    rw [List.filter_map, List.length_map]
    have hfun : p ∘ swapXZ = q := funext hpq
    rw [hfun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; unfold c3Reps; rw [List.filter_append, List.length_append]
    rw [hswap_filter _ (fun A => hasBdyZ A && hasBdyX A) (fun X => by simp [hasBdyZ_swapXZ, hasBdyX_swapXZ, Bool.and_comm])]
    omega
  · rw [h2]; unfold c3Reps; rw [List.filter_append, List.length_append]
    rw [hswap_filter _ (fun A => !hasBdyZ A && hasBdyX A) (fun X => by simp [hasBdyZ_swapXZ, hasBdyX_swapXZ, Bool.and_comm])]
    omega
  · rw [h3]; unfold c3Reps; rw [List.filter_append, List.length_append]
    rw [hswap_filter _ (fun A => hasBdyZ A && !hasBdyX A) (fun X => by simp [hasBdyZ_swapXZ, hasBdyX_swapXZ, Bool.and_comm])]
    omega
  · rw [h4]; unfold c3Reps; rw [List.filter_append, List.length_append]
    rw [hswap_filter _ (fun A => !hasBdyZ A && !hasBdyX A) (fun X => by simp [hasBdyZ_swapXZ, hasBdyX_swapXZ, Bool.and_comm])]
    omega

/-- **Universal Boundary-Hook Coverage Theorem for ALL 876 Uniform Color-Code Schedules**:
 Every valid uniform 7-slot color-code schedule `A` admits a weight-2 boundary-hook
 pair in at least one sector (`hasBdyZ A = true ∨ hasBdyX A = true`). -/
theorem every_validOrder_has_bdyPair (A : Order12) (hA : ValidOrder A) :
    hasBdyZ A = true ∨ hasBdyX A = true := by
  have hmem := (mem_allValidOrders_iff A).mpr hA
  have hzero := allValidOrders_bdy_counts.2.2.2
  by_contra hnot
  push Not at hnot
  have hfz : hasBdyZ A = false := Bool.eq_false_iff.mpr hnot.1
  have hfx : hasBdyX A = false := Bool.eq_false_iff.mpr hnot.2
  have hin : A ∈ allValidOrders.filter (fun X => !hasBdyZ X && !hasBdyX X) :=
    List.mem_filter.mpr ⟨hmem, by simp [hfz, hfx]⟩
  have hnil : allValidOrders.filter (fun X => !hasBdyZ X && !hasBdyX X) = [] :=
    List.eq_nil_of_length_eq_zero hzero
  rw [hnil] at hin
  cases hin

#print axioms validOrder_rotC3
#print axioms validOrder_swapXZ
#print axioms mem_allValidOrders_iff
#print axioms c3Reps_length
#print axioms allValidOrders_length
#print axioms allValidOrders_nodup
#print axioms allValidOrders_bdy_counts
#print axioms every_validOrder_has_bdyPair

end FFDistProofs.ColorCode876
