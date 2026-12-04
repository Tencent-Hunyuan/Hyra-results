import Formal.MultiplexVerifier
import Formal.Proof.LocalAcceptance
import Mathlib.Tactic
namespace HYM072

theorem multiplex_average {S W C : Type} [Fintype S] [DecidableEq S] [Nonempty S] [DecidableEq W]
    [Fintype C] [DecidableEq C] [Nonempty C] (p : S→Bool × (W×C)→Bool × (W×C)) (x y : W) :
    acceptanceEntry (multiplex p) x y=(∑ i : S, acceptanceEntry (p i) x y)/Fintype.card S := by
  let v (s t : S) (a b : C) := ((p s (false,y,a)).2=(p t (false,x,b)).2)
  have enc (s t : S) (a b : C) :
      (multiplex p (false,y,(s,a))).2=(multiplex p (false,x,(t,b))).2 ↔ s=t ∧ v s t a b := by
    simp [multiplex,v,Prod.ext_iff]; tauto
  simp only [acceptanceEntry,Fintype.card_prod,Fintype.sum_prod_type]
  simp_rw [enc]
  have delta (s : S) (a : C) :
      (∑ t : S,∑ b : C, (if s=t ∧ v s t a b then (1:ℚ) else 0))=∑ b : C,if v s s a b then 1 else 0 := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ne; simp [Ne.symm ne]
    · simp
  simp_rw [delta]
  simp only [v,Nat.cast_mul,← Finset.sum_div]
  field_simp

theorem pair_program_compression {V : Type} [Fintype V] [DecidableEq V] (u v : V) (ne : u≠v)
    {D : ℕ} (g : Bool×(Fin 4×Fin D) → Bool×(Fin 4×Fin D)) (x y : Spin V) :
    let E := edgeCoordinates u v ne
    acceptanceEntry (onPair u v ne g) x y =
      if (E x).2=(E y).2 then acceptanceEntry g (pairLabelsEquiv (E x).1) (pairLabelsEquiv (E y).1) else 0 := by
  let E := edgeCoordinates u v ne
  let X := pairLabelsEquiv (E x).1
  let Y := pairLabelsEquiv (E y).1
  have eq (c d : Fin D) :
      (onPair u v ne g (false,y,c)).2=(onPair u v ne g (false,x,d)).2 ↔
      (E x).2=(E y).2 ∧ (g (false,Y,c)).2=(g (false,X,d)).2 := by
    simp only [onPair,Prod.mk.injEq,E.symm.injective.eq_iff,pairLabelsEquiv.symm.injective.eq_iff]
    change ((E.symm (_,_) = E.symm (_,_)) ∧ _) ↔ _
    rw [E.symm.injective.eq_iff]
    simp [X,Y,Prod.ext_iff]; tauto
  change acceptanceEntry _ _ _=if (E x).2=(E y).2 then acceptanceEntry g X Y else 0
  simp only [acceptanceEntry]
  simp_rw [eq]
  by_cases h : (E x).2=(E y).2 <;> simp [h]
end HYM072
