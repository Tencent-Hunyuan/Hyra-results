import Formal.PinSections
import Formal.Proof.PinScan
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PinRows
open Encoding RegisterAction BitArithmetic WeightSummary WeightedRecords Polynomial
theorem chunk_width {α : Type} (xs : List α) (w : α→Bits) (B : ℕ)
    (cap : ∀ e∈xs,(w e).length≤B) : (xs.flatMap w).length≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have hd := cap e (by simp)
    have tl := ih (fun z hz => cap z (by simp [hz]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega

private theorem steps_width (n B : ℕ) (ys : List Entry) (len : ys.length≤B) (nodes : n≤B)
    (cap : ∀ e∈ys,(code false e).length≤B) :
    (singles ys).length≤B ∧ (leftBytes ys).length≤B*B ∧ (crossBytes n ys).length≤B*(5*B+15) := by
  have h : (singles ys).length≤B := (List.length_filter_le ..).trans len
  have old (x : Entry) (hx : x∈singles ys) := cap x (List.mem_filter.mp hx).1
  refine ⟨h,(chunk_width _ _ _ old).trans (Nat.mul_le_mul_right _ h),?_⟩
  unfold crossBytes
  rw [List.mapIdx_eq_zipIdx_map,List.flatMap_map]
  apply (chunk_width _ _ (5*B+15) ?_).trans (Nat.mul_le_mul_right _ (by simpa using h))
  intro e he
  have eq := List.snd_lt_of_mem_zipIdx he
  have v := old _ (List.fst_mem_of_mem_zipIdx he)
  exact (cross_record_width n e.2 e.1).trans (by omega)

theorem member_width (p : Bool) (xs : List Entry) (rest : Bits) (B : ℕ)
    (raw : (xs.flatMap (code p)++rest).length≤B) (e : Entry) (h : e∈xs) : (code p e).length≤B := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem h
  rw [eq] at raw; simp only [List.flatMap_append,List.flatMap_cons,List.length_append] at raw; omega

theorem weighted_prefix_fold (p : Bool) (body : Action R) (F : Polynomial ℕ) :
    ∃ a : Action R,∃ P : Polynomial ℕ,∀ (xs : List Entry) (rest cnt : Bits) (banks : List Entry→Base) (B : ℕ),
    value cnt=xs.length → cnt.length≤B → xs.length≤B → (xs.flatMap (code p)++rest).length≤B →
    (∀ j i, (banks (xs.take j) i).length≤B) →
    (∀ (ys : List Entry) (t : Bits) (e : Entry) (K : ℕ), (∀ i,(parts p (banks ys) t e i).length≤K) →
      Runs body (parts p (banks ys) t e) (parts p (banks (ys++[e])) t e) (F.eval K)) →
    Runs a (clean (banks []) (xs.flatMap (code p)++rest) cnt) (clean (banks xs) rest []) (P.eval B) := by
  obtain ⟨a,P,fold⟩ := weighted_record_fold p body (F.comp (Polynomial.X+1))
  refine ⟨a,P,?_⟩; intro xs rest cnt banks B eq cB nB raw widths step
  have h := fold xs rest cnt (fun j => banks (xs.take j)) B eq cB nB raw (fun j _ => widths j)
  simp only [List.take_zero,List.take_length] at h
  apply h
  intro j lt
  rw [List.take_succ_eq_append_getElem lt,eval_comp,eval_add,eval_X,eval_one]
  apply step
  have sz : (code p xs[j]++tail p xs rest (j+1)).length≤B := by
    have split := congrArg (fun l : List Entry => (l.flatMap (code p)++rest).length) (List.take_append_drop j xs)
    rw [List.drop_eq_getElem_cons lt] at split
    simp only [List.flatMap_append,List.flatMap_cons,List.length_append] at split raw
    simp only [tail,List.length_append]; omega
  simp only [code,Fraction.bits,labelBytes,uint,unarySize,List.length_append,List.length_replicate,List.length_singleton] at sz
  intro i
  cases i <;> simp only [parts,List.length_nil,List.length_cons,List.length_reverse] <;>
    first | exact (widths j _).trans (by omega) | (cases p <;> simp only [ite_false,Bool.false_eq_true,ite_true,List.length_nil,List.length_reverse,uint,
      unarySize,List.length_append,List.length_singleton,List.length_replicate] at sz ⊢ <;> omega) | omega

theorem pin_field_list : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (n B : ℕ) (b : Base) (xs : List Entry) (rest cnt : Bits),
    n≤B → value cnt=xs.length → cnt.length≤B → xs.length≤B → (xs.flatMap (code false)++rest).length≤B →
    (∀ i,(b i).length≤B) → value (b .times)=n → b .tmp=[] →
    Runs a (clean (afterSingles b n []) (xs.flatMap (code false)++rest) cnt) (clean (afterSingles b n xs) rest []) (P.eval B) := by
  obtain ⟨step,F,item⟩ := selected_field_step
  obtain ⟨a,P,fold⟩ := weighted_prefix_fold false step F
  refine ⟨a,P.comp rowSize,?_⟩; intro n B b xs rest cnt node eq cntB num raw bb size tmp
  let W := rowSize.eval B
  have large : B≤W := by simp only [W,rowSize,eval_mul,eval_pow,eval_add,eval_X,eval_one,eval_ofNat]; nlinarith
  rw [eval_comp]
  apply fold xs rest cnt (afterSingles b n) _ eq (cntB.trans large) (num.trans large) (raw.trans large) _ (fun ys t e K w => item b t e n K ys size tmp w)
  intro j i; let ys := xs.take j
  have yl : ys.length≤B := by simp [ys,List.length_take]; omega
  obtain ⟨count,left,cross⟩ := steps_width n B ys yl node (fun e h => member_width false xs rest B raw e ((List.take_sublist j xs).subset h))
  have lw := bb Aux.leftOut; have cw := bb Aux.rightOut
  have nw := canonical_nat_width (singles ys).length
  change (afterSingles b n ys i).length≤_
  cases i <;> first | exact (bb _).trans large | (simp only [afterSingles,buffers,List.length_append,List.length_reverse,W,rowSize,eval_mul,
    eval_pow,eval_add,eval_one,eval_X,eval_ofNat]; nlinarith)

theorem pin_bond_list : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (B : ℕ) (b : Base) (xs : List Entry) (rest cnt : Bits),
    value cnt=xs.length → cnt.length≤B → xs.length≤B → (xs.flatMap (code true)++rest).length≤B →
    (∀ i,(b i).length≤B) → b .tmp=[] →
    Runs a (clean b (xs.flatMap (code true)++rest) cnt) (clean (BondBase b xs) rest []) (P.eval B) := by
  obtain ⟨step,F,item⟩ := straight_program addBond
  obtain ⟨a,P,fold⟩ := weighted_prefix_fold true step F
  refine ⟨a,P.comp (2*Polynomial.X),?_⟩; intro B b xs rest cnt eq cntB num raw bb tmp
  have wt (j : ℕ) (i : Aux) : (BondBase b (xs.take j) i).length≤2*B := by
    have cut := congrArg (fun l : List Entry => (l.flatMap (code true)).length) (List.take_append_drop j xs)
    simp only [List.flatMap_append,List.length_append] at cut raw
    by_cases k : i=.label
    · subst i; simp only [BondBase,Function.update_self,List.length_append,List.length_reverse]; have := bb .label; omega
    · simpa [BondBase,Function.update,k] using (bb i).trans (by omega : B≤2*B)
  have each (ys : List Entry) (t : Bits) (e : Entry) (K : ℕ) (w : ∀ i,(parts true (BondBase b ys) t e i).length≤K) :
      Runs step (parts true (BondBase b ys) t e) (parts true (BondBase b (ys++[e])) t e) (F.eval K) := by
    apply item _ _ _ w
    rw [write_original_bond (BondBase b ys) t e (show BondBase b ys .tmp=[] from tmp)]
    simp [BondBase,Function.update_idem,List.append_assoc]
  have h := fold xs rest cnt (BondBase b) (2*B) eq (by omega) (by omega) (by omega) wt each
  have init : BondBase b []=b := by simp [BondBase]
  simpa only [init,eval_comp,eval_mul,eval_ofNat,eval_X] using h

end HYM072.PinRows
