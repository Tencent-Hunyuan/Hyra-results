import Formal.WordOracle
import Formal.Proof.FormulaCompiler
import Mathlib.Tactic
namespace HYM072
namespace Circuit

theorem word_oracle_correct [DecidableEq κ] (words : κ→Expr ι) (f : ι→ℕ) (o : κ→ℕ) (t L : ℕ)
    (input : ∀ i, f i<t) (output : ∀ i, o i<t) (disjoint : ∀ i j, o i≠f j) (inj : Function.Injective o)
    (budget : ∀ i, (words i).nodes≤L) (ids : List κ) (nd : ids.Nodup) (s : State)
    (clean : ∀ i, t ≤ i → i<t+L → s i=false) :
    let st := run (wordOracle words f o t ids) s
    (∀ i, st (o i)=(if i∈ids then s (o i) ^^ (words i).eval (s ∘ f) else s (o i))) ∧
    (∀ j, (∀ i, j≠o i) → st j=s j) := by
  induction ids generalizing s with
  | nil => simp [wordOracle,run]
  | cons a ids ih =>
    let v := (words a).eval (s ∘ f)
    let s₁ := xorAt (o a) v s
    have first : run ((words a).xorInto f t (o a)) s=s₁ :=
      (clean_formula_oracle _ _ _ _ _ input (disjoint a) (output a) (fun k l h => clean k l (by have := budget a; omega))).1
    have clean₁ : ∀ i, t ≤ i → i<t+L → s₁ i=false := by
      intro i l u; simp [s₁,xorAt,show i≠o a by have := output a; omega,clean _ l u]
    have same : s₁ ∘ f=s ∘ f := by funext i; simp [s₁,xorAt,Function.comp_def,(disjoint a i).symm]
    obtain ⟨dest,elsewhere⟩ := ih (List.nodup_cons.mp nd).2 s₁ clean₁
    simp only [wordOracle,List.flatMap_cons,program_append,first]
    change (∀ i, run (wordOracle words f o t ids) s₁ (o i)=_) ∧ (∀ j, _ → run (wordOracle words f o t ids) s₁ j=_)
    constructor
    · intro i
      rw [dest,same]
      by_cases e : i=a
      · subst i; simp [s₁,xorAt,v,(List.nodup_cons.mp nd).1]
      · have ne : o i≠o a := fun h => e (inj h)
        simp [e,s₁,xorAt,ne]
    · intro j h; rw [elsewhere _ h]; simp [s₁,xorAt,h a]

theorem word_oracle_length (words : κ→Expr ι) (f : ι→ℕ) (o : κ→ℕ) (t L : ℕ)
    (budget : ∀ i, (words i).nodes≤L) (ids : List κ) :
    (wordOracle words f o t ids).length ≤ ids.length*(6*L+1) := by
  induction ids with
  | nil => simp [wordOracle]
  | cons a ids ih =>
    change (((words a).xorInto f t (o a))++wordOracle words f o t ids).length≤_
    rw [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    have bound := compiled_length (words a) f t
    simp only [Expr.xorInto,List.length_append,List.length_reverse,List.length_cons,List.length_nil]
    have := budget a; omega

theorem swapped_bits (a b : ℕ) (ab : a≠b) (s : State) :
    run (swapPair a b) s=fun i => if i=a then s b else if i=b then s a else s i := by
  funext i
  by_cases ha : i=a <;> by_cases hb : i=b <;>
    simp_all [swapPair,run,Gate.act,Gate.target,Gate.trigger,Ne.symm ab] <;> cases s a <;> cases s b <;> decide

theorem swapped_registers (a b : κ→ℕ) (ia : Function.Injective a) (ib : Function.Injective b)
    (sep : ∀ i j, a i≠b j) (ids : List κ) (nd : ids.Nodup) (s : State) :
    let st := run (ids.flatMap (fun i => swapPair (a i) (b i))) s
    (∀ i∈ids, st (a i)=s (b i) ∧ st (b i)=s (a i)) ∧
    (∀ k, (∀ i∈ids, k≠a i ∧ k≠b i) → st k=s k) := by
  induction ids generalizing s with
  | nil => simp [run]
  | cons i ids ih =>
    let p := run (swapPair (a i) (b i)) s
    have eq : p=fun k => if k=a i then s (b i) else if k=b i then s (a i) else s k := swapped_bits _ _ (sep i i) _
    obtain ⟨h,untouched⟩ := ih (List.nodup_cons.mp nd).2 p
    simp only [List.flatMap_cons,program_append]
    constructor
    · intro j mem
      rcases List.mem_cons.mp mem with rfl|tail
      · rw [untouched,untouched]
        · simp [eq,(sep j j).symm]
        · intro k hk; exact ⟨(sep k j).symm,fun e => (List.nodup_cons.mp nd).1 ((ib e).symm ▸ hk)⟩
        · intro k hk; exact ⟨fun e => (List.nodup_cons.mp nd).1 ((ia e).symm ▸ hk),sep j k⟩
      · have diff : j≠i := by rintro rfl; exact (List.nodup_cons.mp nd).1 tail
        change run _ p _=_ ∧ run _ p _=_
        rw [(h j tail).1,(h j tail).2,eq]
        simp [sep,(sep i j).symm,show a j≠a i from fun e => diff (ia e),show b j≠b i from fun e => diff (ib e)]
    · intro k outside
      change run _ p _=_
      rw [untouched k (fun j h => outside j (List.mem_cons_of_mem i h)),eq]
      simp [(outside i List.mem_cons_self).1,(outside i List.mem_cons_self).2]
end Circuit
end HYM072
