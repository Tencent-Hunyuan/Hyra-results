import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace HYM072

abbrev Config (n : ℕ) := Fin n → Bool
abbrev QMatrix (n : ℕ) := Matrix (Config n) (Config n) ℂ

def flipBit {n : ℕ} (u : Fin n) (x : Config n) : Config n :=
  fun i => if i = u then !(x u) else x i

def flipPerm {n : ℕ} (u : Fin n) : Equiv.Perm (Config n) where
  toFun := flipBit u
  invFun := flipBit u
  left_inv x := by ext i; by_cases h : i = u <;> simp [flipBit,h]
  right_inv x := by ext i; by_cases h : i = u <;> simp [flipBit,h]

def zSign {n : ℕ} (u : Fin n) (x : Config n) : ℂ := if x u then -1 else 1

noncomputable def pauliX {n : ℕ} (u : Fin n) : QMatrix n := (flipPerm u).permMatrix ℂ
noncomputable def pauliZ {n : ℕ} (u : Fin n) : QMatrix n := Matrix.diagonal (zSign u)

noncomputable def localA {n : ℕ} (u : Fin n) : QMatrix n :=
  -pauliX u + (3/4 : ℂ) • pauliZ u

noncomputable def localZZ {n : ℕ} (u v : Fin n) : QMatrix n :=
  Matrix.diagonal fun x => zSign u x * zSign v x

/-- Computational basis 00, 01, 10, 11. The order of the endpoints is significant. -/
def hStar : Matrix (Fin 4) (Fin 4) ℚ :=
  !![3/2, 0, -1, 0; 0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 10]

end HYM072
