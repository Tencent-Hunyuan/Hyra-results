import Formal.Pauli
import Formal.Rounding

namespace HYM072

/-- One occurrence. The list can repeat this support, in either orientation. -/
inductive Term (n : ℕ) where
  | a (u : Fin n)
  | zz (u v : Fin n) (distinct : u ≠ v)
deriving DecidableEq

noncomputable def Term.matrix {n : ℕ} : Term n → QMatrix n
  | .a u => localA u
  | .zz u v _ => localZZ u v

noncomputable def occMatrix {n : ℕ} (xs : List (Term n)) : QMatrix n :=
  (xs.map Term.matrix).sum

noncomputable def weightedMatrix {n : ℕ} (xs : List (ℚ × Term n)) : QMatrix n :=
  (xs.map fun (w, t) => (w : ℂ) • t.matrix).sum

def expandTerms {n : ℕ} (s : ℕ) (xs : List (ℚ × Term n)) : List (Term n) :=
  xs.flatMap fun (w, t) => List.replicate (repeats s w) t

end HYM072
