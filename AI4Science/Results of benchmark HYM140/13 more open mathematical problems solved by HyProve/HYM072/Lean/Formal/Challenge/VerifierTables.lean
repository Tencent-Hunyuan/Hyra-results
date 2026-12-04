import Formal.LocalRounding

namespace HYM072
open Matrix

theorem selected_substochastic (M r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ) (Λ : ℚ)
    (positive : 0≤Λ) (scale : 32*Λ≤(2:ℚ)^r)
    (mid : |valueDyadic v t|≤129/128*Λ) (symm : ∀ a b, H a b=H b a)
    (columns : ∀ b, (M:ℚ)*∑ a,|valueDyadic u (H a b)|≤Λ)
    (off : ∀ a b, a≠b → H a b≤0) :
    let B := selectLocal M r u v t H
    (∀ a b, B a b=B b a) ∧ (∀ a b, 0≤B a b) ∧ (∀ b, ∑ a,B a b≤1) := by
  sorry


theorem selected_coin_table (M r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ) (Λ : ℚ)
    (positive : 0≤Λ) (scale : 32*Λ≤(2:ℚ)^r)
    (mid : |valueDyadic v t|≤129/128*Λ) (symm : ∀ a b, H a b=H b a)
    (columns : ∀ b, (M:ℚ)*∑ a,|valueDyadic u (H a b)|≤Λ)
    (off : ∀ a b, a≠b → H a b≤0) :
    let B := selectLocal M r u v t H
    let R := coinPrecision r u v
    ∃ T, checkedCoins B R=some T ∧ ∀ a b, (T.count a b:ℚ)/2^R=B a b := by
  sorry


theorem idle_coin_table (r u v : ℕ) :
    let R := coinPrecision r u v
    ∃ T, checkedCoins idleLocal R=some T ∧ ∀ a b, (T.count a b:ℚ)/2^R=idleLocal a b := by
  sorry

end HYM072
