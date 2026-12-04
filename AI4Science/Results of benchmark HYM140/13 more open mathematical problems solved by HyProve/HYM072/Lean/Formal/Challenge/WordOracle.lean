import Formal.WordOracle

namespace HYM072
namespace Circuit

theorem word_oracle_correct [DecidableEq κ] (words : κ→Expr ι) (f : ι→ℕ) (o : κ→ℕ) (t L : ℕ)
    (input : ∀ i, f i<t) (output : ∀ i, o i<t) (disjoint : ∀ i j, o i≠f j) (inj : Function.Injective o)
    (budget : ∀ i, (words i).nodes≤L) (ids : List κ) (nd : ids.Nodup) (s : State)
    (clean : ∀ i, t ≤ i → i<t+L → s i=false) :
    let st := run (wordOracle words f o t ids) s
    (∀ i, st (o i)=(if i∈ids then s (o i) ^^ (words i).eval (s ∘ f) else s (o i))) ∧
    (∀ j, (∀ i, j≠o i) → st j=s j) := by
  sorry


theorem word_oracle_length (words : κ→Expr ι) (f : ι→ℕ) (o : κ→ℕ) (t L : ℕ)
    (budget : ∀ i, (words i).nodes≤L) (ids : List κ) :
    (wordOracle words f o t ids).length ≤ ids.length*(6*L+1) := by
  sorry


theorem swapped_bits (a b : ℕ) (ab : a≠b) (s : State) :
    run (swapPair a b) s=fun i => if i=a then s b else if i=b then s a else s i := by
  sorry


theorem swapped_registers (a b : κ→ℕ) (ia : Function.Injective a) (ib : Function.Injective b)
    (sep : ∀ i j, a i≠b j) (ids : List κ) (nd : ids.Nodup) (s : State) :
    let st := run (ids.flatMap (fun i => swapPair (a i) (b i))) s
    (∀ i∈ids, st (a i)=s (b i) ∧ st (b i)=s (a i)) ∧
    (∀ k, (∀ i∈ids, k≠a i ∧ k≠b i) → st k=s k) := by
  sorry

end Circuit
end HYM072
