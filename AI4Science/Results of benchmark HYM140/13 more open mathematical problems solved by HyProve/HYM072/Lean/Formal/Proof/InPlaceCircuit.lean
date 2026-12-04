import Formal.InPlaceCircuit
import Formal.Proof.WordOracle
import Mathlib.Tactic
namespace HYM072
namespace Circuit

theorem implement_involution (F : Fin n→Expr (Fin n)) (inv : Function.Involutive (expressed F)) (L : ℕ)
    (size : ∀ i, (F i).nodes≤L) (s : State) (clean : ∀ k, n≤k → k<2*n+L → s k=false) :
    let out := run (inPlace F) s
    (∀ i : Fin n, out i=(F i).eval (fun j => s j.val)) ∧ (∀ k, n≤k → out k=s k) ∧
      (inPlace F).length≤2*n*(6*L+1)+3*n := by
  let a := fun i : Fin n => i.val
  let b := fun i : Fin n => n+i.val
  let ids := List.finRange n
  have a0 (i : Fin n) : a i<n := i.isLt
  have b0 (i : Fin n) : n≤b i := by dsimp [b]; omega
  have left (i : Fin n) : a i<2*n := by have := a0 i; omega
  have right (i : Fin n) : b i<2*n := by dsimp [b]; omega
  have sep (i j : Fin n) : a i≠b j := by have := a0 i; have := b0 j; omega
  have ia : Function.Injective a := fun _ _ h => Fin.ext h
  have ib : Function.Injective b := by intro i j h; apply Fin.ext; exact Nat.add_left_cancel h
  let p₁ := wordOracle F a b (2*n) ids
  let p₂ := wordOracle F b a (2*n) ids
  let swaps := ids.flatMap fun i => swapPair (a i) (b i)
  let s₁ := run p₁ s
  let s₂ := run p₂ s₁
  let out := run swaps s₂
  have nd := List.nodup_finRange n
  have z (k : ℕ) (l : 2*n≤k) (u : k<2*n+L) : s k=false := clean k (by omega) u
  obtain ⟨v₁,e₁⟩ := word_oracle_correct F a b (2*n) L left right (fun i j => (sep j i).symm) ib size ids nd s z
  have av (i : Fin n) : s₁ (a i)=s (a i) := e₁ _ (sep i)
  have bv : s₁ ∘ b=expressed F (s ∘ a) := by
    funext i
    have zb := clean (b i) (b0 i) (by have := right i; omega)
    simpa only [Function.comp_apply,expressed,ids,List.mem_finRange,ite_true,zb,Bool.false_xor] using v₁ i
  have z₁ (k : ℕ) (l : 2*n≤k) (u : k<2*n+L) : s₁ k=false :=
    (e₁ k (fun i => by have := right i; omega)).trans (z k l u)
  obtain ⟨v₂,e₂⟩ := word_oracle_correct F b a (2*n) L right left sep ia size ids nd s₁ z₁
  have az (i : Fin n) : s₂ (a i)=false := by
    have twice := congrFun (inv (s ∘ a)) i
    rw [← bv] at twice
    change (F i).eval (s₁ ∘ b)=s (a i) at twice
    simpa only [ids,List.mem_finRange,ite_true,av,twice,Bool.xor_self] using v₂ i
  have final := swapped_registers a b ia ib sep ids nd s₂
  have result : run (inPlace F) s=out := by simp only [inPlace,program_append]; rfl
  rw [result]
  refine ⟨?_,?_,?_⟩
  · intro i
    have active := (final.1 i (List.mem_finRange i)).1
    have untouched := e₂ (b i) (fun j => (sep j i).symm)
    exact active.trans (untouched.trans (congrFun bv i))
  · intro k hk
    by_cases kr : k<2*n
    · let i : Fin n := ⟨k-n,by omega⟩
      have eq : b i=k := by dsimp [b,i]; omega
      rw [← eq]
      exact (final.1 i (List.mem_finRange i)).2.trans ((az i).trans (clean _ (b0 i) (by have := right i; omega)).symm)
    · have na (i : Fin n) : k≠a i := by have := left i; omega
      have nb (i : Fin n) : k≠b i := by have := right i; omega
      exact (final.2 k (fun i _ => ⟨na i,nb i⟩)).trans ((e₂ k na).trans (e₁ k nb))
  · have len₁ := word_oracle_length F a b (2*n) L size ids
    have len₂ := word_oracle_length F b a (2*n) L size ids
    have ls : swaps.length=n*3 := by simp [swaps,ids,List.length_flatMap,swapPair,Nat.mul_comm]
    have count : ids.length=n := List.length_finRange
    change (p₁++p₂++swaps).length≤_
    simp only [List.length_append,ls]
    change p₁.length≤_ at len₁
    change p₂.length≤_ at len₂
    rw [count] at len₁ len₂
    nlinarith only [len₁,len₂]
end Circuit
end HYM072
