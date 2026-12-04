import Formal.WeightCopies
import Formal.Proof.WeightCopies
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.WeightSummary
open RegisterAction WeightedRecords Encoding BitArithmetic Polynomial

private theorem prefix_bound (p : Bool) (s B : ℕ) (xs : List Entry) (label : ∀ e∈xs,(labelBytes p e.2).length≤B)
    (cap : ∀ e∈xs,repeats s e.1.value≤B) :
    expandedCount s xs≤xs.length*B ∧ (expandedBytes p s xs).length≤xs.length*(B*B) := by
  induction xs with
  | nil => simp [expandedCount,expandedBytes]
  | cons e xs ih =>
    obtain ⟨n,l⟩ := ih (fun q h => label q (List.mem_cons_of_mem _ h)) (fun q h => cap q (List.mem_cons_of_mem _ h))
    have first := cap e List.mem_cons_self
    have product := Nat.mul_le_mul first (label e List.mem_cons_self)
    change repeats s e.1.value+expandedCount s xs≤(xs.length+1)*B ∧
      (copiesOf (labelBytes p e.2) (repeats s e.1.value)++expandedBytes p s xs).length≤(xs.length+1)*(B*B)
    simp only [List.length_append,copies_length,Nat.succ_mul]; omega

private theorem part_bound (p : Bool) (b : Base) (e : Entry) (rest : Bits) (B : ℕ) (bb : ∀ i,(b i).length≤B)
    (raw : (code p e++rest).length≤B) :
    ∀ i,(parts p b rest e i).length≤B+1 := by
  simp only [code,Fraction.bits,labelBytes,uint,unarySize,List.length_append,List.length_replicate,List.length_singleton] at raw
  intro i; cases i <;> simp only [parts,List.length_nil,List.length_cons,List.length_reverse] <;>
    first | exact (bb _).trans (by omega) | (cases p <;> simp only [ite_false,Bool.false_eq_true,ite_true,List.length_nil,List.length_reverse,uint,
      unarySize,List.length_append,List.length_singleton,List.length_replicate] at raw ⊢ <;> omega) | omega

theorem expanded_list_program (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (xs : List Entry) (rest cnt : Bits) (base : Base) (s B : ℕ),
    (∀ i,(base i).length≤B) → (xs.flatMap (code p)++rest).length≤B → xs.length≤B → cnt.length≤B → value cnt=xs.length →
    value (base .scale)=s → base .times=[] → base .label=[] → base .tmp=[] →
    (∀ e∈xs,0≤e.1.value ∧ repeats s e.1.value≤B) →
    Runs a (clean (tally base p 0 []) (xs.flatMap (code p)++rest) cnt)
      (clean (tally base p (expandedCount s xs) (expandedBytes p s xs).reverse) rest []) (P.eval B) := by
  obtain ⟨one,F,applyOne⟩ := repeat_one_item p
  let W : Polynomial ℕ := Polynomial.X*(Polynomial.X*Polynomial.X)+Polynomial.X*Polynomial.X+Polynomial.X+3
  obtain ⟨all,G,loop⟩ := weighted_record_fold p one (F.comp (W+1))
  -- The list fold receives W(B). Its callback may use the same larger size bound.
  refine ⟨all,G.comp W,?_⟩; intro xs rest cnt base s B bb size nB cB cntVal scale timesE labelE tmpE weight
  let count := fun j => expandedCount s (xs.take j)
  let acc := fun j => (expandedBytes p s (xs.take j)).reverse
  let d := fun j => tally base p (count j) (acc j)
  have large : B≤W.eval B := by simp [W,eval_add,eval_mul]; omega
  have labels (e : Entry) (h : e∈xs) : (labelBytes p e.2).length≤B := by
    obtain ⟨l,r,eq⟩ := List.append_of_mem h
    rw [eq] at size; simp only [List.flatMap_append,List.flatMap_cons,List.length_append,code] at size; omega
  have width (j : ℕ) (i : Aux) : (d j i).length≤W.eval B := by
    have sub := (List.take_sublist j xs).subset
    have ⟨n,bytes⟩ := prefix_bound p s B (xs.take j) (fun e h => labels e (sub h)) (fun e h => (weight e (sub h)).2)
    have nl : (xs.take j).length≤B := by simp [List.length_take]; omega
    have cb := n.trans (Nat.mul_le_mul_right _ nl)
    have ub := bytes.trans (Nat.mul_le_mul_right _ nl)
    have plen := crude_uint_size (count j); rw [uint_size] at plen
    change count j≤B*B at cb
    by_cases o : i=dest p
    · subst i
      simp only [d,tally,Function.update_self,acc,List.length_reverse,W,eval_add,eval_mul,eval_X,eval_ofNat]; omega
    · by_cases t : i=.total
      · subst i
        simp only [d,tally,Function.update_of_ne o,Function.update_self,List.length_reverse,W,eval_add,eval_mul,eval_X,eval_ofNat]; omega
      · simpa [d,tally,Function.update,o,t] using (bb i).trans large
  have step (j : ℕ) (lt : j<xs.length) :
      Runs one (parts p (d j) (tail p xs rest (j+1)) xs[j]) (parts p (d (j+1)) (tail p xs rest (j+1)) xs[j]) ((F.comp (W+1)).eval (W.eval B)) := by
    have grow (j : ℕ) : j≤W.eval j := by simp [W,eval_add,eval_mul]; omega
    have raw : (code p xs[j]++tail p xs rest (j+1)).length≤B := by
      have split := congrArg (fun l : List Entry => (l.flatMap (code p)++rest).length) (List.take_append_drop j xs)
      rw [List.drop_eq_getElem_cons lt] at split
      simp only [List.flatMap_append,List.flatMap_cons,List.length_append] at split size
      simp only [tail,List.length_append]; omega
    have bd := part_bound p (d j) xs[j] _ (W.eval (W.eval B)) (fun i => (width j i).trans (grow _)) (raw.trans (large.trans (grow _)))
    have valid := weight xs[j] (List.getElem_mem lt)
    have action := applyOne base (count j) (acc j) (tail p xs rest (j+1)) xs[j] s _ scale timesE labelE tmpE valid.1 bd
      (valid.2.trans ((large.trans (grow _)).trans (by omega)))
    have nStep : count (j+1)=count j+repeats s xs[j].1.value := by
      dsimp only [count,expandedCount]; rw [List.take_succ_eq_append_getElem lt,List.map_append,List.sum_append]; simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have aStep : acc (j+1)=(copiesOf (labelBytes p xs[j].2) (repeats s xs[j].1.value)).reverse++acc j := by
      dsimp only [acc,expandedBytes]; rw [List.take_succ_eq_append_getElem lt,List.flatMap_append,List.reverse_append]; simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    simpa only [d,nStep,aStep,eval_comp,eval_add,eval_one] using action
  have allRun := loop xs rest cnt d (W.eval B) cntVal (cB.trans large) (nB.trans large) (size.trans large) (fun j _ => width j) step
  simpa only [eval_comp,d,count,acc,List.take_zero,List.take_length,expandedCount,expandedBytes,List.flatMap_nil,List.map_nil,List.sum_nil,List.reverse_nil] using allRun

end HYM072.WeightSummary
