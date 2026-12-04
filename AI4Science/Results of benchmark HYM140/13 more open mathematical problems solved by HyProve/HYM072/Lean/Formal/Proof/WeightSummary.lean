import Formal.WeightSummary
import Formal.Proof.WeightedRecords
import Formal.Proof.WordTests
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace WeightSummary
open RegisterAction BitArithmetic Encoding Polynomial WeightedRecords

theorem count_field_program (dest : Aux) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Base) (n : ℕ) (t : Bits) (B : ℕ),
    (∀ i,(clean b (uint n++t) [] i).length≤B) →
    Runs a (clean b (uint n++t) []) (clean (withCount b dest n) t (payload n).reverse) (P.eval B) := by
  obtain ⟨a,P,h⟩ := straight_program (readCount dest)
  refine ⟨a,P,fun b n t B bound => h _ _ _ bound ?_⟩
  simp only [straightEval,readCount,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,clean,
    read_uint_code,replacePair,Function.update_self,Option.map_some,bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> first | rfl | rename_i k; by_cases eq : k=dest <;> simp [Function.update,clean,withCount,eq]

theorem part_weight_value (p : Bool) (b : Base) (t : Bits) (e : Entry) :
    weightExpr.eval (fun i => value (parts p b t e i))=e.1.value ∧
    0<weightExpr.den.eval (fun i => value (parts p b t e i)) := by
  have num (n : ℕ) : value (payload n).reverse=n := by simp [word_value_unpack,unpack_payload]
  refine ⟨ratio_expression_fraction _ _ _ _ _ ?_ (num _) (num _),?_⟩
  · cases h : e.1.negative <;> simp [WordExpr.eval,parts,value,h]
  · change 0<value (payload e.1.denominator).reverse; rw [num]; exact e.1.positive

theorem weight_flag_fold (p : Bool) (limit : RatioExpr R) (rb : ℕ → ℚ)
    (boundValue : ∀ x,limit.eval x=rb (x (.aux .size))) (den : ∀ x,0<limit.den.eval x) :
    ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Base) (first : Bool) (xs : List Entry) (t count : Bits) (B : ℕ),
      b .valid=[first] → 0<B → (∀ i,(b i).length≤B) → (xs.flatMap (code p)++t).length≤B →
      value count=xs.length → count.length≤B → xs.length≤B →
      Runs a (clean b (xs.flatMap (code p)++t) count)
        (clean (flags b (first && xs.all (weightOK (rb (value (b .size)))))) t []) (P.eval B) := by
  let e := testWeight limit
  obtain ⟨body,Q,compiled⟩ := straight_program ([.assign (.aux .valid) e] : List (Instruction R))
  let C := Q.comp (Polynomial.X+1)
  obtain ⟨a,P,fold⟩ := weighted_record_fold p body C
  refine ⟨a,P,?_⟩; intro b first xs t cnt B init pos bound txt eq cntLen num
  let ok := weightOK (rb (value (b .size)))
  let flag := fun j => first && (xs.take j).all ok
  let base := fun j => flags b (flag j)
  have origin : base 0=b := by simp [base,flags,flag,←init]
  have width (j : ℕ) (i : Aux) : (base j i).length≤B := by
    by_cases h : i=.valid <;> simp [base,flags,Function.update,h] <;> first | omega | exact bound _
  have step (j : ℕ) (lt : j<xs.length) : Runs body (parts p (base j) (tail p xs t (j+1)) xs[j])
      (parts p (base (j+1)) (tail p xs t (j+1)) xs[j]) (C.eval B) := by
    let s := parts p (base j) (tail p xs t (j+1)) xs[j]
    let v := fun i => value (s i)
    have fv := part_weight_value p (base j) (tail p xs t (j+1)) xs[j]
    have lv : limit.eval v=rb (value (b .size)) := boundValue v
    have f : value (s (.aux .valid))=(flag j).toNat := by change value [flag j]=_; cases flag j <;> rfl
    have we := nonnegative_test_value weightExpr v fv.2
    have wt := le_test_value weightExpr limit v fv.2 (den v)
    change weightExpr.eval v=xs[j].1.value ∧ _ at fv
    rw [fv.1] at we wt; rw [lv] at wt
    have inner := and_word_eval _ _ v _ _ we wt
    change (WordExpr.input (Reg.aux Aux.valid)).eval v=(flag j).toNat at f
    have numeric := and_word_eval (WordExpr.input (Reg.aux Aux.valid)) _ v (flag j) _ f inner
    have val : e.digits s=[flag j && ok xs[j]] := by
      apply comparison_digits
      change (testWeight limit).eval v=_
      simpa [ok,weightOK,testWeight] using numeric
    have taller : (xs[j].1.bits++labelBytes p xs[j].2++tail p xs t (j+1)).length≤B := by
      have split := congrArg (fun l : List Entry => (l.flatMap (code p)++t).length) (List.take_append_drop j xs)
      rw [List.drop_eq_getElem_cons lt] at split
      simp only [List.flatMap_append,List.flatMap_cons,List.length_append,code] at split txt ⊢
      simp only [tail,List.length_append]; omega
    have bytes : (code p xs[j]).length+(tail p xs t (j+1)).length≤B := by simpa [code,Nat.add_assoc] using taller
    simp only [code,Fraction.bits,labelBytes,uint,unarySize,List.length_append,List.length_replicate,List.length_singleton] at bytes
    have widths (i : R) : (s i).length≤B+1 := by
      cases i <;> simp only [s,parts,List.length_nil,List.length_cons,List.length_reverse] <;>
        first | exact (width j _).trans (by omega) | (cases p <;> simp_all only [ite_false,Bool.false_eq_true,ite_true,List.length_nil,List.length_reverse,uint,unarySize,List.length_append,List.length_singleton,List.length_replicate] <;> omega) | omega
    have next : flag (j+1)=(flag j && ok xs[j]) := by
      dsimp only [flag]; rw [List.take_succ_eq_append_getElem lt]; simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]
    rw [show C.eval B=Q.eval (B+1) by simp [C,eval_comp,eval_add]]
    apply compiled _ _ _ widths
    simp only [straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,Option.bind_some,pure]
    change some (Function.update s (.aux .valid) (e.digits s))=_
    rw [val,←next]; congr 1; funext i; cases i <;> first | rfl | rename_i k; by_cases h : k=.valid <;> simp [s,parts,base,flags,Function.update,h]
  have whole := fold xs t cnt base B eq cntLen num txt (fun j _ => width j) step
  simpa only [origin,base,flag,List.take_length,ok] using whole

end WeightSummary
end HYM072
