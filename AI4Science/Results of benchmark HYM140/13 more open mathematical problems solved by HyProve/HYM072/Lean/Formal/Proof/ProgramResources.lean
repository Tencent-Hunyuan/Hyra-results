import Formal.InPlaceCircuit
import Formal.Proof.InPlaceCircuit
import Mathlib.Tactic
namespace HYM072
namespace Circuit

theorem word_program_resources (words : κ→Expr ι) (f : ι→ℕ) (o : κ→ℕ) (t L : ℕ)
    (input : ∀ i, f i<t) (output : ∀ i, o i<t) (size : ∀ i, (words i).nodes≤L)
    (ids : List κ) (g : Gate) (h : g∈wordOracle words f o t ids) :
    g.Valid ∧ ∀ j, g.Uses j → j<t+L := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  change g∈(_++[_]++_) at hi
  have compiled (hg : g∈(words i).compile f t) : g.Valid ∧ ∀ j, g.Uses j → j<t+L := by
    refine ⟨compiled_gate_valid _ _ _ input g hg,?_⟩
    intro j uses
    by_contra! up
    apply compiled_wires _ f t j (fun k => by have := input k; omega) (.inr (by have := size i; omega)) g hg uses
  rcases List.mem_append.mp hi with first|last
  · rcases List.mem_append.mp first with origin|copy
    · exact compiled origin
    · simp only [List.mem_singleton] at copy; subst g
      exact ⟨(output i).ne',by intro j hj; rcases hj with h|h <;> have := output i <;> have := nodes_positive (words i) <;> have := size i <;> omega⟩
  · exact compiled (List.mem_reverse.mp last)

theorem in_place_program_resources (F : Fin n→Expr (Fin n)) (L : ℕ) (size : ∀ i, (F i).nodes≤L)
    (g : Gate) (mem : g∈inPlace F) : g.Valid ∧ ∀ j, g.Uses j → j<2*n+L := by
  let a := fun i : Fin n => i.val
  let b := fun i : Fin n => n+i.val
  let ids := List.finRange n
  have al (i : Fin n) : a i<2*n := by dsimp [a]; omega
  have bl (i : Fin n) : b i<2*n := by dsimp [b]; omega
  have sep (i : Fin n) : a i≠b i := by dsimp [a,b]; omega
  change g∈wordOracle F a b (2*n) ids++wordOracle F b a (2*n) ids++ids.flatMap (fun i => swapPair (a i) (b i)) at mem
  rcases List.mem_append.mp mem with m|s
  · rcases List.mem_append.mp m with h|h
    · exact word_program_resources F a b _ L al bl size ids g h
    · exact word_program_resources F b a _ L bl al size ids g h
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp s
    simp only [swapPair,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;>
      constructor <;> first | exact sep i | exact (sep i).symm | (intro j h; rcases h with rfl|rfl <;> have := al i <;> have := bl i <;> omega)
end Circuit
end HYM072
