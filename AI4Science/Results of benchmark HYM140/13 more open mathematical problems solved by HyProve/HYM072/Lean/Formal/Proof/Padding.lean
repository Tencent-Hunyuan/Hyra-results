import Formal.Padding
import Formal.Proof.Occurrences
import Formal.Proof.Graph
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
variable {n : ℕ}

private theorem pad_entry (k : ℕ) (A : QMatrix n) (x y : Config n) (z w : Config k) :
    padMatrix k A (Fin.append x z) (Fin.append y w) = A x y * (if z=w then 1 else 0) := by
  change padMatrix k A (Fin.appendEquiv n k (x,z)) (Fin.appendEquiv n k (y,w)) = _
  simp [padMatrix,kronecker_apply,one_apply]

private theorem pad_ext (k : ℕ) {A B : QMatrix (n+k)} (h : ∀ x y : Config n, ∀ z w : Config k,
    A (Fin.append x z) (Fin.append y w) = B (Fin.append x z) (Fin.append y w)) : A=B := by
  ext a b
  obtain ⟨⟨x,z⟩,rfl⟩ := (Fin.appendEquiv n k).surjective a
  obtain ⟨⟨y,w⟩,rfl⟩ := (Fin.appendEquiv n k).surjective b
  exact h x y z w

private theorem flip_append (k : ℕ) (u : Fin n) (x : Config n) (z : Config k) :
    flipBit (u.castAdd k) (Fin.append x z) = Fin.append (flipBit u x) z := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [flipBit]
  | right i =>
    have h : i.natAdd n ≠ u.castAdd k := by
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    simp [flipBit,h]

private theorem append_eq (k : ℕ) (x y : Config n) (z w : Config k) :
    Fin.append x z = Fin.append y w ↔ x=y ∧ z=w := by
  change Fin.appendEquiv n k (x,z) = Fin.appendEquiv n k (y,w) ↔ _
  simp

private theorem x_entry_pad {m : ℕ} (u : Fin m) (i j : Config m) :
    pauliX u i j = if flipBit u i = j then 1 else 0 := by
  simp [pauliX, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,flipPerm,eq_comm]

theorem term_padding (k : ℕ) (t : Term n) : (t.pad k).matrix = padMatrix k t.matrix := by
  apply pad_ext
  intro x y z w
  rw [pad_entry]
  cases t with
  | a u =>
    simp only [Term.pad, Term.matrix, localA, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      x_entry_pad,flip_append,pauliZ,diagonal_apply,append_eq, zSign, Fin.append_left]
    split_ifs <;> simp_all
  | zz u v h =>
    simp only [Term.pad,Term.matrix,localZZ,diagonal_apply,append_eq,zSign,Fin.append_left]
    split_ifs <;> simp_all

theorem occurrences_padded (k : ℕ) (xs : List (Term n)) :
    occMatrix (xs.map (Term.pad k)) = padMatrix k (occMatrix xs) := by
  induction xs with
  | nil => simp [occMatrix,padMatrix]
  | cons t ts ih =>
    change (t.pad k).matrix + occMatrix (ts.map (Term.pad k)) = padMatrix k (t.matrix+occMatrix ts)
    rw [term_padding, ih]
    apply pad_ext k
    intro x y z w
    by_cases h : z=w <;> simp [pad_entry,add_mul,h]

private theorem occ_herm (xs : List (Term n)) : (occMatrix xs).IsHermitian := by
  induction xs with
  | nil => exact isHermitian_zero
  | cons t ts ih =>
    apply IsHermitian.add _ ih
    cases t with
    | a u => exact a_hermitian u
    | zz u v h =>
      apply isHermitian_diagonal_of_self_adjoint
      funext i; cases a : i u <;> cases b : i v <;> simp [zSign,a,b]

theorem rounded_padded_energy (k s : ℕ) (hs : 0 < s) (xs : List (ℚ × Term n))
    (hw : ∀ p ∈ xs, 0 ≤ p.1) :
    |matrixGround (occMatrix ((expandTerms s xs).map (Term.pad k))) -
      s*matrixGround (weightedMatrix xs)| ≤ 5/8*xs.length := by
  rw [occurrences_padded,padMatrix,reindex_ground,isolated_register _ (occ_herm _)]
  · exact occurrence_ground_error s hs xs hw
  · unfold IsHermitian; rw [conjTranspose_kronecker,(occ_herm _).eq,conjTranspose_one]

end HYM072
