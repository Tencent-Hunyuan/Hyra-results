import Formal.LocalAcceptance

namespace HYM072

theorem dyadic_coin_table (B : Matrix (Fin 4) (Fin 4) ℚ) (R : ℕ)
    (symm : ∀ a b, B a b=B b a) (columns : ∀ b, ∑ a,B a b≤1)
    (integral : ∀ a b, ∃ z : ℕ, (2:ℚ)^R*B a b=z)
    (diag : ∀ a, Even (matrixCoins B R a a)) :
    ∃ T, checkedCoins B R=some T ∧ ∀ a b, (T.count a b:ℚ)/2^R=B a b := by
  sorry


theorem controlled_acceptance_blocks {S : Type} [DecidableEq S] {D : ℕ} (pos : 0<D)
    (χ : S→Bool) (g : Bool × (Fin 4×Fin D)→Bool × (Fin 4×Fin D)) (s t : S) (a b : Fin 4) :
    acceptanceEntry (conditionalPair χ g) (s,a) (t,b)=
      if s=t then (if χ s then acceptanceEntry g a b else if a=b then 1/2 else 0) else 0 := by
  sorry


theorem local_verifier_matrix {S : Type} [DecidableEq S] (B : Matrix (Fin 4) (Fin 4) ℚ) (R : ℕ)
    (symm : ∀ a b, B a b=B b a) (columns : ∀ b, ∑ a,B a b≤1)
    (integral : ∀ a b, ∃ z : ℕ, (2:ℚ)^R*B a b=z) (even : ∀ a, Even (matrixCoins B R a a)) :
    ∃ T, checkedCoins B R=some T ∧ T.reversibleProgram.length≤coinVerifierGateBound R ∧
    ∀ (χ : S→Bool) (s t : S) (a b : Fin 4),
      acceptanceEntry (conditionalPair χ T.physicalGate) (s,a) (t,b)=
      ((if s=t ∧ a=b then 1 else 0)+(if s=t ∧ χ s=true then B a b else 0))/2 := by
  sorry

end HYM072
