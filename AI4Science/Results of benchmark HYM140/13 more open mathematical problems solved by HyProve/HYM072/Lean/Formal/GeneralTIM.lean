import Formal.IsingTransfer
import Formal.Longitudinal
namespace HYM072
/-- The active transverse fields after conjugation. -/
def gaugeFields {n : ℕ} (t : Fin n→ℚ) :=
  (List.ofFn (fun i => (|t i|, i))).filter (fun z => z.1≠0)
def timBonds {n : ℕ} (J : Fin n→Fin n→ℚ) : List (ℚ × WitnessPair (Fin n)) :=
  (List.ofFn (fun u => (List.ofFn (fun v =>
    if h : u<v then [(J u v,⟨u,v,ne_of_lt h⟩)] else [])).flatten)).flatten
def timListing {n : ℕ} (J : Fin n→Fin n→ℚ) (t : Fin n→ℚ) : PauliListing n :=
  ⟨gaugeFields t,timBonds J⟩
def anchorJ {n : ℕ} (J : Fin n→Fin n→ℚ) (g : Fin n→ℚ) : Fin (n+1)→Fin (n+1)→ℚ :=
  Fin.cases (Fin.cases 0 g) (fun u => Fin.cases 0 (J u))
def anchorT {n : ℕ} (t : Fin n→ℚ) : Fin (n+1)→ℚ := Fin.cases 0 t
def anchorSplit (n : ℕ) : Config (n+1) ≃ Bool × Config n := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm
def generalTIMToWeighted {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (a b : ℚ) :=
  signedToWeighted (timListing (anchorJ J g) (anchorT t)) a b
end HYM072
