import Formal.LocalAcceptance
import Formal.Proof.ReversibleVerifier
import Mathlib.Tactic
namespace HYM072

theorem dyadic_coin_table (B : Matrix (Fin 4) (Fin 4) ℚ) (R : ℕ)
    (symm : ∀ a b, B a b=B b a) (columns : ∀ b, ∑ a,B a b≤1)
    (integral : ∀ a b, ∃ z : ℕ, (2:ℚ)^R*B a b=z)
    (diag : ∀ a, Even (matrixCoins B R a a)) :
    ∃ T, checkedCoins B R=some T ∧ ∀ a b, (T.count a b:ℚ)/2^R=B a b := by
  let c := matrixCoins B R
  have exactC (a b : Fin 4) : (c a b:ℚ)=(2:ℚ)^R*B a b := by
    obtain ⟨i,hi⟩ := integral a b
    simp [c,matrixCoins,hi]
  have sc (a b : Fin 4) : c a b=c b a := by simp [c,matrixCoins,symm a b]
  have rows (a : Fin 4) : ∑ b,c a b≤2^R := by
    have row : ∑ b,B a b=∑ b,B b a := Finset.sum_congr rfl (fun b _ => symm a b)
    have pos := mul_le_mul_of_nonneg_left (columns a) (by positivity : 0≤(2:ℚ)^R)
    have bound : (∑ b,(c a b:ℚ))≤(2:ℚ)^R := by simpa only [exactC,← Finset.mul_sum,row,mul_one] using
        (show ∑ b,(2:ℚ)^R*B a b ≤(2:ℚ)^R from by rw [← Finset.mul_sum,row]; simpa using pos)
    exact_mod_cast bound
  let T : CoinTable (2^R) := ⟨c,sc,rows,diag⟩
  have test : (∀ a b, c a b=c b a) ∧ (∀ a, ∑ b,c a b≤2^R) ∧ (∀ a, c a a%2=0) :=
    ⟨sc,rows,fun a => Nat.even_iff.mp (diag a)⟩
  refine ⟨T,?_,?_⟩
  · unfold checkedCoins; dsimp only; rw [dif_pos test]
  · intro a b; change (c a b:ℚ)/2^R=B a b
    rw [exactC]; field_simp

theorem controlled_acceptance_blocks {S : Type} [DecidableEq S] {D : ℕ} (pos : 0<D)
    (χ : S→Bool) (g : Bool × (Fin 4×Fin D)→Bool × (Fin 4×Fin D)) (s t : S) (a b : Fin 4) :
    acceptanceEntry (conditionalPair χ g) (s,a) (t,b)=
      if s=t then (if χ s then acceptanceEntry g a b else if a=b then 1/2 else 0) else 0 := by
  by_cases st : s=t
  · subst t
    cases h : χ s with
    | true => simp [acceptanceEntry,conditionalPair,h,Prod.ext_iff]
    | false =>
      have nz : (D:ℚ)≠0 := by exact_mod_cast pos.ne'
      by_cases ab : a=b <;> simp [acceptanceEntry,conditionalPair,h,ab,Ne.symm,Fintype.card_fin] <;> field_simp
  · simp [acceptanceEntry,conditionalPair,st,Ne.symm st]

theorem local_verifier_matrix {S : Type} [DecidableEq S] (B : Matrix (Fin 4) (Fin 4) ℚ) (R : ℕ)
    (symm : ∀ a b, B a b=B b a) (columns : ∀ b, ∑ a,B a b≤1)
    (integral : ∀ a b, ∃ z : ℕ, (2:ℚ)^R*B a b=z) (even : ∀ a, Even (matrixCoins B R a a)) :
    ∃ T, checkedCoins B R=some T ∧ T.reversibleProgram.length≤coinVerifierGateBound R ∧
    ∀ (χ : S→Bool) (s t : S) (a b : Fin 4),
      acceptanceEntry (conditionalPair χ T.physicalGate) (s,a) (t,b)=
      ((if s=t ∧ a=b then 1 else 0)+(if s=t ∧ χ s=true then B a b else 0))/2 := by
  obtain ⟨T,read,entries⟩ := dyadic_coin_table B R symm columns integral even
  have cert := T.two_qubit_reversible_verifier
  refine ⟨T,read,cert.1,?_⟩
  intro χ s t a b
  rw [controlled_acceptance_blocks (by positivity),cert.2.2.2,entries]
  by_cases st : s=t <;> cases h : χ s <;> by_cases ab : a=b <;> simp [st,h,ab] <;> ring
end HYM072
