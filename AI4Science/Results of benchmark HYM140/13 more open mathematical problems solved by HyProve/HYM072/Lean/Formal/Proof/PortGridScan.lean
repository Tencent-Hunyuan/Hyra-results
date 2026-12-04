import Formal.PortGridScan
import Formal.Proof.PortArithmeticWords
import Formal.Proof.WeightedRecords
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortGridScan
open BitArithmetic Encoding RegisterAction Polynomial
variable {X : Type} [DecidableEq X]

theorem select_word_value (c x y : WordExpr R) (v : R → ℕ) (b : Bool) (bit : c.eval v=b.toNat) :
    (selectWord c x y).eval v=if b then x.eval v else y.eval v := by
  cases b <;> simp [selectWord,WordExpr.eval,Operation.apply,numeral_eval,bit]

private theorem first_succ (test : ℕ → Bool) (skip : test 0=false) (j : ℕ) :
    firstMatch test (j+1)=if (decide (firstMatch test j=0) && test j) then j else firstMatch test j := by
  rw [firstMatch,List.range_succ,List.find?_append]
  cases h : (List.range j).find? test with
  | none => cases t : test j <;> simp [firstMatch,h,t]
  | some i =>
    have good := List.find?_some h
    have pos : i≠0 := by intro eq; subst i; simp_all
    simp [firstMatch,h,pos]

private theorem first_le (test : ℕ → Bool) (j : ℕ) : firstMatch test j≤j := by
  unfold firstMatch; cases eq : (List.range j).find? test with
  | none => simp
  | some i => exact (List.mem_range.mp (List.mem_of_find?_eq_some eq)).le

private theorem scan_step (e : WordExpr (Reg X)) (b : X → Bits) (test : ℕ → Bool) (skip : test 0=false) (j : ℕ)
    (bit : e.eval (fun k => value (state b [] j (firstMatch test j) k))=(test j).toNat) :
    straightEval (iteration e) (state b [] j (firstMatch test j))=some (state b [] (j+1) (firstMatch test (j+1))) := by
  let s := state b [] j (firstMatch test j)
  let v := fun i => value (s i)
  have num (n : ℕ) : value (payload n).reverse=n := by simp [word_value_unpack,unpack_payload]
  have i : (WordExpr.input (Reg.index (X:=X))).eval v=j := num j
  have r : (WordExpr.input (Reg.found (X:=X))).eval v=firstMatch test j := num _
  have unset : (WordExpr.bin .lt (.input (Reg.found (X:=X))) (.numeral 1)).eval v=(decide (firstMatch test j=0)).toNat := by
    change (decide ((WordExpr.input (Reg.found (X:=X))).eval v<(WordExpr.numeral 1).eval v)).toNat=_
    simp [r,numeral_eval]
  have chosen : (remember e).eval v=firstMatch test (j+1) := by
    rw [remember,select_word_value _ _ _ v _ (and_word_eval _ _ _ _ _ unset bit),i,r,first_succ test skip j]
  have parse (n : ℕ) : readUInt (uint n)=some (n,[]) := by simpa using read_uint_code n []
  change straightEval (iteration e) s=_
  simp only [straightEval,iteration,List.foldlM_cons,List.foldlM_nil,Instruction.eval,FieldLayout.write,Function.update_self,
    parse,replacePair,WordExpr.eval,Operation.apply,Function.update_of_ne (show Reg.index (X:=X)≠Reg.found from fun h => nomatch h),
    bind,Option.map_some,Option.bind_some,pure]
  congr 1
  funext k; cases k <;> first | rfl | (change (payload ((remember e).eval v)).reverse=_; rw [chosen]; rfl) |
    (change (payload ((WordExpr.input (Reg.index (X:=X))).eval v+(WordExpr.numeral 1).eval _)).reverse=_; rw [i,numeral_eval]; rfl)

theorem grid_scan_program (e : WordExpr (Reg X)) : ∃ a : Action (Reg X),∃ P : Polynomial ℕ,
    ∀ (b : X → Bits) (cnt : Bits) (test : ℕ → Bool) (B : ℕ),
    test 0=false → cnt.length≤B → value cnt≤B → (∀ x,(b x).length≤B) →
    (∀ j,j<value cnt → e.eval (fun k => value (state b [] j (firstMatch test j) k))=(test j).toNat) →
    Runs a (state b cnt 0 0) (state b [] (value cnt) (firstMatch test (value cnt))) (P.eval B) := by
  obtain ⟨body,F,run⟩ := straight_program (iteration e)
  let W : Polynomial ℕ := Polynomial.X + 1
  let P := 8*Polynomial.X+4+(Polynomial.X+1)*(F.comp W+16*Polynomial.X+20)
  refine ⟨body.counted .clock,P,?_⟩; intro b cnt test B skip len cap widths correct
  let states := fun j => state b [] j (firstMatch test j)
  let s := state b cnt 0 0
  have init : Function.update s .clock []=states 0 := by funext i; cases i <;> rfl
  have one (j : ℕ) (lt : j<value (s .clock)) : Runs body (states j) (states (j+1)) (F.eval (W.eval B)) := by
    have le := (show j<value cnt from lt).le.trans cap
    have sz (k : ℕ) (hk : k≤B) : (payload k).length≤W.eval B := by
      have t := crude_uint_size k; rw [uint_size] at t; simp [W,eval_add]; omega
    apply run _ _ _ _ (scan_step e b test skip j (correct j lt))
    intro k; cases k <;> simp only [states,state,List.length_reverse,List.length_nil,Nat.zero_le] <;>
      first | exact sz j le | exact sz _ ((first_le test j).trans le) | exact (widths _).trans (by simp [W,eval_add])
  obtain ⟨t,bound,exec⟩ := run_counted .clock body s states _ init one
  change t≤8*cnt.length+4+(value cnt+1)*(F.eval (W.eval B)+16*cnt.length+20) at bound
  have prod := Nat.mul_le_mul (Nat.add_le_add_right cap 1)
    (by omega : F.eval (W.eval B)+16*cnt.length+20≤F.eval (W.eval B)+16*B+20)
  exact ⟨t,by simp only [P,eval_add,eval_mul,eval_one,eval_X,eval_comp,eval_ofNat]; omega,exec⟩
end HYM072.PortGridScan
