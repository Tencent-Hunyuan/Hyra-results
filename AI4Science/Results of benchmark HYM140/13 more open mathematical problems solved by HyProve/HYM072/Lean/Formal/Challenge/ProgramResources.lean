import Formal.InPlaceCircuit

namespace HYM072
namespace Circuit

theorem word_program_resources (words : κ→Expr ι) (f : ι→ℕ) (o : κ→ℕ) (t L : ℕ)
    (input : ∀ i, f i<t) (output : ∀ i, o i<t) (size : ∀ i, (words i).nodes≤L)
    (ids : List κ) (g : Gate) (h : g∈wordOracle words f o t ids) :
    g.Valid ∧ ∀ j, g.Uses j → j<t+L := by
  sorry


theorem in_place_program_resources (F : Fin n→Expr (Fin n)) (L : ℕ) (size : ∀ i, (F i).nodes≤L)
    (g : Gate) (mem : g∈inPlace F) : g.Valid ∧ ∀ j, g.Uses j → j<2*n+L := by
  sorry

end Circuit
end HYM072
