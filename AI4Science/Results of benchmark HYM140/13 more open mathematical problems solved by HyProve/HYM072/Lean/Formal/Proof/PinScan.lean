import Formal.PinScan
import Formal.Proof.PinRows
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PinRows
open Encoding BitArithmetic RegisterAction WeightedRecords WeightSummary Polynomial
private theorem buf_step (b : Base) (n : ℕ) (xs : List Entry) (e : Entry) :
    afterSingles b n (xs++[e])=
    if active e then buffers b ((singles xs).length+1)
      ((code false e).reverse++afterSingles b n xs .leftOut)
      ((code true (crossRecord n (singles xs).length e)).reverse++afterSingles b n xs .rightOut)
    else afterSingles b n xs := by
  cases h : active e <;> simp [h,afterSingles,leftBytes,crossBytes,singles,List.filter_append,List.mapIdx_append,buffers,List.append_assoc]

theorem selected_field_step : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Base) (t : Bits) (e : Entry) (n B : ℕ) (xs : List Entry),
    value (b .times)=n → b .tmp=[] → (∀ i,(parts false (afterSingles b n xs) t e i).length≤B) →
    Runs a (parts false (afterSingles b n xs) t e) (parts false (afterSingles b n (xs++[e])) t e) (P.eval B) := by
  obtain ⟨mark,F,markRun⟩ := straight_program ([.assign .count activeWord] : List (Instruction R))
  obtain ⟨body,G,step⟩ := straight_program activeStep
  refine ⟨mark.seq (body.counted .count), F+12+2*(G+36),?_⟩
  intro b t e n B xs sz empty widths
  let s := parts false (afterSingles b n xs) t e
  let start := Function.update s .count [active e]
  let final := parts false (afterSingles b n (xs++[e])) t e
  have num : value (s .num)=e.1.numerator := canonical_nat_value _
  have bit : activeWord.digits s=[active e] := by
    apply comparison_digits
    simp [activeWord,WordExpr.eval,Operation.apply,numeral_eval,num,active]
  have prep : Runs mark s start (F.eval B) := markRun _ _ _ widths (by
    simp [straightEval,Instruction.eval,bit,start])
  have cnt : value (start .count)=(active e).toNat := by
    change value [active e]=_; cases active e <;> rfl
  let states := fun j : ℕ => if j=0 then s else final
  have init : Function.update start .count []=states 0 := by
    dsimp [start,states]; rw [Function.update_idem]; change Function.update s .count (s .count)=s; exact Function.update_eq_self ..
  have each (j : ℕ) (lt : j<value (start .count)) : Runs body (states j) (states (j+1)) (G.eval B) := by
    rw [cnt] at lt
    cases act : active e with
    | false => simp [act] at lt
    | true =>
      have jz : j=0 := by simp [act] at lt; omega
      subst j; simp only [states,if_true,Nat.zero_add,one_ne_zero,if_false]
      apply step _ _ _ widths
      unfold final; rw [buf_step,if_pos act]
      exact write_active_field false b t e n (singles xs).length _ _ sz empty
  have all := run_counted .count body start states (G.eval B) init each
  have endEq : states (value (start .count))=final := by
    rw [cnt]; cases he : active e with
    | true => rfl
    | false => simp [states,final,s,buf_step,he]
  rw [endEq] at all
  have len : (start .count).length=1 := rfl
  obtain ⟨j,h,c⟩ := run_sequence _ _ _ _ _ _ _ prep all
  refine ⟨j,?_,c⟩
  rw [cnt,len] at h
  cases he : active e <;> simp only [he,Bool.toNat_true,Bool.toNat_false,eval_add,eval_mul,eval_ofNat] at h ⊢ <;> omega

private theorem payload_multiple (a : ℕ) (b : ℕ) (h : b≤5) :
    (payload (b*a)).length≤(payload a).length+3 := by
  have pos : 0<(payload a).length := by
    by_cases az : a=0
    · simp [az,payload]
    · simp [payload,az,Nat.digits_ne_nil_iff_ne_zero, List.length_pos_iff]
  have fits := (payload_fits pos).mp (le_refl (payload a).length)
  apply (payload_fits (by omega)).mpr
  rw [pow_add]; norm_num
  nlinarith

theorem cross_record_width (n j : ℕ) (e : Entry) :
    (code true (crossRecord n j e)).length≤(code false e).length+2*(n+j+1)+13 := by
  have a := payload_multiple e.1.numerator 5 (by decide)
  have b := payload_multiple e.1.denominator 4 (by decide)
  have v := crude_uint_size (n+j)
  simp only [crossRecord,code,PinArithmetic.scaledFraction,Fraction.bits,labelBytes,List.append_nil,
    Bool.false_eq_true,ite_false,ite_true,List.length_append,List.length_singleton,uint_size] at *; omega
end HYM072.PinRows
