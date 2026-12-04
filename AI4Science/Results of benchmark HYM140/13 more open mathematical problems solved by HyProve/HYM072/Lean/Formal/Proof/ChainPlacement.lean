import Formal.ChainPlacement
import Formal.Proof.PhysicalChains
import Formal.Proof.Pin
import Mathlib.Tactic
namespace HYM072
open Matrix
variable {n M : ℕ}

private theorem other_mediators (x y : ChainConfig M) (j : Fin M) (b : Bool) :
    (∀ k d, (k,d)≠(j,b) → chainDigit (x k) d=chainDigit (y k) d) ↔
    (∀ k, k≠j → x k=y k) ∧ chainDigit (x j) (!b)=chainDigit (y j) (!b) := by
  constructor
  · intro h
    refine ⟨fun k hk => chainDigit.injective (funext (fun d => h k d (by simp [hk]))),h j (!b) (by cases b <;> simp)⟩
  · rintro ⟨far,bit⟩ k d ne
    by_cases h : k=j
    · subst k
      have e : d = !b := by cases d <;> cases b <;> simp_all
      simpa [e] using bit
    · rw [far k h]

private theorem fixed_preserves_second (a b c d : Bool) (h : b≠d) :
    fixedInteraction (a,b) (c,d)=0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [fixedInteraction,hStar,pairIndex]

private theorem mediator_work_entry (j : Fin M) (b : Bool) (w : Fin n)
    (s t : Config n) (x y : ChainConfig M) :
    edgeOp fixedInteraction (.inr (j,b),.inl w) (packedChains n M (s,x)) (packedChains n M (t,y)) =
      if s=t ∧ (∀ k, k≠j → x k=y k) ∧ chainDigit (x j) (!b)=chainDigit (y j) (!b) then
        fixedInteraction (chainDigit (x j) b,s w) (chainDigit (y j) b,t w) else 0 := by
  let P := packedChains n M
  let check := ∀ i : ChainSites n M, i≠.inr (j,b) → i≠.inl w → P (s,x) i=P (t,y) i
  have test : check ↔ (∀ i, i≠w → s i=t i) ∧ (∀ k, k≠j → x k=y k) ∧
      chainDigit (x j) (!b)=chainDigit (y j) (!b) := by
    rw [← other_mediators]
    simp [check,P,packedChains,Sum.forall,Prod.forall]
  change (if check then fixedInteraction (chainDigit (x j) b,s w) (chainDigit (y j) b,t w) else 0)=_
  by_cases localEq : s w=t w
  · have rest : (∀ i, i≠w → s i=t i) ↔ s=t := by
      constructor
      · intro h; funext i; by_cases eq : i=w
        · simpa [eq] using localEq
        · exact h i eq
      · rintro rfl i _; rfl
    rw [rest] at test
    by_cases h : check
    · simp only [if_pos h,if_pos (test.mp h)]
    · simp only [if_neg h,if_neg (fun e => h (test.mpr e))]
  · simp only [fixed_preserves_second _ _ _ _ localEq,ite_self]

private theorem mediator_pair_entry (j : Fin M) (s t : Config n) (x y : ChainConfig M) :
    edgeOp fixedInteraction (.inr (j,true),.inr (j,false)) (packedChains n M (s,x)) (packedChains n M (t,y)) =
      if s=t ∧ (∀ k, k≠j → x k=y k) then
        fixedInteraction (dBit (x j),cBit (x j)) (dBit (y j),cBit (y j)) else 0 := by
  let P := packedChains n M
  let check := ∀ i : ChainSites n M, i≠.inr (j,true) → i≠.inr (j,false) → P (s,x) i=P (t,y) i
  have test : check ↔ s=t ∧ (∀ k, k≠j → x k=y k) := by
    constructor
    · intro h; refine ⟨funext fun i => h (.inl i) (by simp) (by simp),?_⟩
      intro k ne; apply chainDigit.injective; funext d
      exact h (.inr (k,d)) (by simp [ne]) (by simp [ne])
    · rintro ⟨rfl,far⟩ (i|⟨k,d⟩) one two
      · rfl
      · have ne : k≠j := by rintro rfl; cases d <;> simp_all
        change chainDigit (x k) d=chainDigit (y k) d
        rw [far k ne]
  change (if check then fixedInteraction (dBit (x j),cBit (x j)) (dBit (y j),cBit (y j)) else 0)=_
  by_cases h : check
  · simp only [if_pos h,if_pos (test.mp h)]
  · simp only [if_neg h,if_neg (fun e => h (test.mpr e))]

theorem physical_graph_coordinates (u v : Fin M → Fin n) :
    (graphOp fixedInteraction (chainGraph u v)).submatrix (packedChains n M) (packedChains n M) =
      workFibres (fun s => fibreSum (fun j => physicalEdgeFibre (s (u j)) (s (v j)))) := by
  ext ⟨s,x⟩ ⟨t,y⟩
  simp only [graphOp,chainGraph,Finset.sum_image (chain_pair_injective u v).injOn,submatrix_apply,Matrix.sum_apply,
    Fintype.sum_prod_type,Fin.sum_univ_three,chainPair,ite_true]
  simp only [show (1 : Fin 3) ≠ 0 by decide,show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide,if_false,ite_false,
    mediator_work_entry,mediator_pair_entry]
  simp only [workFibres,fibre_sum_slots,Matrix.sum_apply,chainSlot]
  by_cases e : s=t
  · subst t
    simp only [true_and,ite_true]
    apply Finset.sum_congr rfl; intro j _
    by_cases far : ∀ k, k≠j → x k=y k
    · simp [mediator_work_entry,mediator_pair_entry,far,physicalEdgeFibre,chainEdges,chainDigit,fixedInteraction,oneOn,ite_mul,mul_ite]
      split_ifs <;> first | (exfalso; tauto) | ring
    · simp [mediator_work_entry,mediator_pair_entry,far]
  · simp [mediator_work_entry,mediator_pair_entry,e]
end HYM072
