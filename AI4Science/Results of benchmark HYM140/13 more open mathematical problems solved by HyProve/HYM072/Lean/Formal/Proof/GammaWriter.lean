import Formal.GammaWriter
import Formal.Proof.WordConversion
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BinaryWriter
open StackProgram WordWriter Polynomial

private theorem up_i (x d c o l : List Bool) : Function.update (tapes x d c o) Slot.input l=tapes l d c o := by funext k; cases k <;> rfl
private theorem up_c (x d c o l : List Bool) : Function.update (tapes x d c o) Slot.counter l=tapes x l c o := by funext k; cases k <;> rfl
private theorem up_s (x d c o l : List Bool) : Function.update (tapes x d c o) Slot.scratch l=tapes x d l o := by funext k; cases k <;> rfl
private theorem up_o (x d c o l : List Bool) : Function.update (tapes x d c o) Slot.output l=tapes x d c l := by funext k; cases k <;> rfl
private theorem get_i (x d c o : List Bool) : tapes x d c o .input=x := rfl
private theorem get_c (x d c o : List Bool) : tapes x d c o .counter=d := rfl
private theorem get_s (x d c o : List Bool) : tapes x d c o .scratch=c := rfl
private theorem get_o (x d c o : List Bool) : tapes x d c o .output=o := rfl
attribute [local simp] up_i up_c up_s up_o get_i get_c get_s get_o

private theorem join_bound {p q : Cmd} {s t u : Mem} {m n : ℕ}
    (a : Within p s m t) (b : Within q t n u) : Within (.seq p q) s (m+n) u := by
  obtain ⟨i,li,hi⟩ := a; obtain ⟨j,lj,hj⟩ := b; exact ⟨_,Nat.add_le_add li lj,.seq hi hj⟩

private theorem double_step (a : ℕ) (d out : List Bool) (v : Flag) :
    Within doubleScratch ⟨v,tapes [] d (unary a) out⟩ (10*a+4) ⟨none,tapes [] d (unary (2*a)) out⟩ := by
  let data (j : ℕ) := tapes (unary (2*j)) d [] out
  have first := consume_stack_execution Slot.scratch (.seq (put .input true) (put .input true))
    (unary a) data 2 v (by
      intro j _ b rest
      refine ⟨some b,2,le_rfl,?_⟩
      have r := Executes.seq (Executes.step (Op.push Slot.input (fun _ : Flag => true)) ⟨some b,tapes (unary (2*j)) d rest out⟩)
        (Executes.step (Op.push Slot.input (fun _ => true)) _)
      simpa [data,Op.exec,put,unary,Nat.mul_succ,List.replicate_succ] using r)
  let data' (j : ℕ) := tapes [] d (unary j) out
  have last := consume_stack_execution Slot.input (put .scratch true) (unary (2*a)) data' 1 none (by
    intro j _ b rest
    refine ⟨some b,1,le_rfl,?_⟩
    simpa [data',put,Op.exec,unary,List.replicate_succ] using
      Executes.step (Op.push Slot.scratch (fun _ : Flag => true)) ⟨some b,tapes rest d (unary j) out⟩)
  simp [data,data',unary] at first last
  have run := join_bound first last
  rw [show 10*a+4=a*4+2+(2*a*3+2) by ring]
  exact run

private theorem accumulate_power (d out : List Bool) (v : Flag) :
    Within (consume .counter doubleScratch) ⟨v,tapes [] d [true] out⟩
      (d.length*(10*2^d.length+6)+2) ⟨none,tapes [] [] (unary (2^d.length)) out⟩ := by
  let data j := tapes [] [] (unary (2^j)) out
  have run := consume_stack_execution Slot.counter doubleScratch d data (10*2^d.length+4) v (by
    intro j hj b rest
    obtain ⟨m,hm,step⟩ := double_step (2^j) rest out (some b)
    refine ⟨none,m,?_,?_⟩
    · have h : 2^j ≤ 2^d.length := Nat.pow_le_pow_right (by decide) hj.le
      omega
    · simpa [data,pow_succ,Nat.mul_comm] using step)
  simpa [data,unary] using run

private theorem write_accumulator (m : ℕ) (out : List Bool) :
    Within (consume .scratch (put .output true)) ⟨none,tapes [] [] (unary m) out⟩ (3*m+2)
      ⟨none,tapes [] [] [] (unary m++out)⟩ := by
  let data j := tapes [] [] [] (unary j++out)
  have run := consume_stack_execution Slot.scratch (put .output true) (unary m) data 1 none (by
    intro j _ b rest
    refine ⟨some b,1,le_rfl,?_⟩
    simpa [data,put,Op.exec,unary,List.replicate_succ] using
      Executes.step (Op.push Slot.output (fun _ : Flag => true)) ⟨some b,tapes [] [] rest (unary j++out)⟩)
  simpa [data,unary,Nat.mul_comm] using run

theorem pred_digits_clog (n : ℕ) : (n-1).bits.length = Nat.clog 2 n := by
  rw [Nat.size_eq_bits_len]
  cases n with
  | zero => decide
  | succ n =>
    simp only [Nat.add_one_sub_one]
    apply Nat.le_antisymm
    · apply Nat.size_le.mpr
      exact Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)
    · apply (Nat.clog_le_iff_le_pow (by decide)).mpr
      exact Nat.succ_le_of_lt (Nat.lt_size_self n)

theorem ceil_power_growth (n : ℕ) : 2^Nat.clog 2 n ≤ 2*(n+1) := by
  by_cases hn : n ≤ 1
  · simp [Nat.clog_of_right_le_one hn]; omega
  · have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) (by omega : 1<n)
    cases e : Nat.clog 2 n with
    | zero => simp; omega
    | succ j => simp [e] at h; rw [pow_succ]; omega

theorem ceil_power_execution (n : ℕ) (out : List Bool) (v : Flag) :
    Within roundPower ⟨v,tapes (unary n) [] [] out⟩ (60*(n+1)^2+20)
      ⟨none,tapes [] [] [] (unary (2^Nat.clog 2 n)++out)⟩ := by
  let x := unary (n-1)
  have cut : (pop .input).exec ⟨v,tapes (unary n) [] [] out⟩ =
      ⟨(unary n).head?,tapes x [] [] out⟩ := by cases n <;> simp [pop,Op.exec,x,unary,List.replicate_succ]
  have start := Executes.step (pop .input) ⟨v,tapes (unary n) [] [] out⟩
  rw [cut] at start
  have count := count_input_execution x out (unary n).head?
  let ds := x.length.bits
  have add := Executes.step (Op.push Slot.scratch (fun _ : Flag => true)) ⟨none,tapes [] ds [] out⟩
  simp only [Op.exec,get_s,up_s] at add
  have work := accumulate_power ds out none
  have write := write_accumulator (2^ds.length) out
  have run := join_bound (p:=.op (pop .input)) ⟨1,le_rfl,start⟩
    (join_bound count (join_bound (p:=put .scratch true) ⟨1,le_rfl,add⟩ (join_bound work write)))
  have sz : ds.length=Nat.clog 2 n := by simp [ds,x,unary,pred_digits_clog]
  rw [sz] at run
  obtain ⟨m,hm,ok⟩ := run
  refine ⟨m,hm.trans ?_,ok⟩
  have l : x.length≤n := by simp [x,unary]
  have e : Nat.clog 2 n ≤ n := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    exact (Nat.lt_two_pow_self).le
  have h := ceil_power_growth n
  have a := Nat.mul_le_mul l (show 6*x.length+7≤6*n+7 by omega)
  have b := Nat.mul_le_mul e (show 10*2^Nat.clog 2 n+6≤20*n+26 by omega)
  nlinarith only [a,b,h]

theorem ceil_power_converter : Nonempty (Converter (fun n => unary (2^Nat.clog 2 n))) := by
  refine ⟨{ W := Bool, finiteWork := inferInstance, eqWork := inferInstance, code := roundPower.allocate bitWork,
            time := 60*(X+1)^2+20, correct := ?_ }⟩
  intro n out v
  have frame (x o : List Bool) (v : Flag) : bitWork.extend ⟨v,tapes x [] [] o⟩ (fun _ => []) = ⟨v,bank x o⟩ := by
    unfold Allocation.extend; congr 1; funext j
    cases j with
    | input | output => rfl
    | work b => cases b <;> rfl
  have cert := register_allocation_bound bitWork (fun _ => []) (ceil_power_execution n out v)
  simpa [frame,eval_add,eval_mul,eval_pow] using cert

end BinaryWriter
end HYM072
