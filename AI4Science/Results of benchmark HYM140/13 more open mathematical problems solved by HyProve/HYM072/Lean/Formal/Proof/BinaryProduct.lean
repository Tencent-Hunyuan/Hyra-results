import Formal.BinaryProduct
import Formal.Proof.BinaryTransfer
import Formal.Proof.BitArithmetic
import Formal.Proof.RegisterProgram
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open StackProgram

private theorem join {p q : MulCmd} {s t u : Memory MulSlot (Control Bool)} {m n : ℕ}
    (a : Within p s m t) (b : Within q t n u) : Within (.seq p q) s (m+n) u := by
  obtain ⟨i,li,hi⟩ := a; obtain ⟨j,lj,hj⟩ := b; exact ⟨_,Nat.add_le_add li lj,.seq hi hj⟩

theorem sum_digits_size (x y : List Bool) : (sumDigits x y false).length≤max x.length y.length+1 := by
  have len (f : Transducer Bool) (w : ℕ) (v : Bool) (x y : List Bool) : (scanned f w v x y).2.length=w := by
    induction w generalizing v x y with
    | zero => rfl
    | succ w ih => simp only [scanned,List.length_cons]; rw [ih]
  simp only [sumDigits,List.length_append,len]; split_ifs <;> simp

private theorem partial_size (x pre : List Bool) : (partialProduct x pre).length≤x.length+2*pre.length := by
  have loop (p a : List Bool) : (p.foldl (stepProduct x) a).length≤max x.length a.length+2*p.length := by
    induction p generalizing a with
    | nil => simp
    | cons b p ih =>
      have size : (stepProduct x a b).length≤max x.length a.length+2 := by
        cases b <;> simp only [stepProduct,Bool.false_eq_true,ite_false,List.length_cons,ite_true]
        · omega
        · have h := sum_digits_size (false::a) x; simp only [List.length_cons] at h; omega
      have h := ih (stepProduct x a b)
      simp only [List.foldl_cons,List.length_cons]; omega
  simpa [partialProduct] using loop pre []

theorem product_digits_size (x y : List Bool) : (productDigits x y).length≤x.length+2*y.length := by
  simpa [productDigits] using partial_size x y.reverse

private theorem append_value (x y : List Bool) : value (x++y)=value x+2^x.length*value y := by
  induction x with
  | nil => simp [value]
  | cons b x ih => simp [value,ih,pow_succ]; ring

theorem product_digits_value (x y : List Bool) : value (productDigits x y)=value x*value y := by
  have eval (p a : List Bool) : value (p.foldl (stepProduct x) a)=2^p.length*value a+value x*value p.reverse := by
    induction p generalizing a with
    | nil => simp [value]
    | cons b p ih =>
      have digit : value (stepProduct x a b)=2*value a+b.toNat*value x := by
        cases b <;> simp [stepProduct,sum_digits_value,value]
      simp only [List.foldl_cons,ih,digit,List.length_cons,pow_succ,List.reverse_cons,append_value,List.length_reverse]
      cases b <;> simp [value] <;> ring
  simpa [productDigits,partialProduct,value] using eval y.reverse []

private theorem add_frame (x d scan a c tmp rev next out a' c' rev' next' : List Bool) (v : Control Bool) :
    adderSlots.extend ⟨v,tapes a' c' rev' next'⟩ (mulTapes x d scan a c tmp rev next out)=
      ⟨v,mulTapes x d scan a' c' tmp rev' next' out⟩ := by
  unfold Allocation.extend; congr 1; funext k; cases k <;> rfl

private theorem save_factor (x d scan a c tmp rev next out : List Bool) (v : Control Bool) :
    Within (pour .factor [.temp]) ⟨v,mulTapes x d scan a c tmp rev next out⟩ (x.length*4+2)
      ⟨packBit none,mulTapes [] d scan a c (x.reverse++tmp) rev next out⟩ := by
  have run := pour_stack_execution MulSlot.factor [.temp] (by decide) (by decide) (mulTapes x d scan a c tmp rev next out) v
  have final : Function.update (prefixed [.temp] x.reverse (mulTapes x d scan a c tmp rev next out)) .factor [] =
      mulTapes [] d scan a c (x.reverse++tmp) rev next out := by funext k; cases k <;> rfl
  change Within _ _ _ ⟨_,Function.update (prefixed [.temp] x.reverse (mulTapes x d scan a c tmp rev next out)) .factor []⟩ at run
  rw [final] at run; exact run

private theorem restore_two (x d scan a c tmp rev next out : List Bool) (v : Control Bool) :
    Within (pour .temp [.factor,.duplicate]) ⟨v,mulTapes x d scan a c tmp rev next out⟩ (tmp.length*5+2)
      ⟨packBit none,mulTapes (tmp.reverse++x) d scan a (tmp.reverse++c) [] rev next out⟩ := by
  have run := pour_stack_execution MulSlot.temp [.factor,.duplicate] (by decide) (by decide) (mulTapes x d scan a c tmp rev next out) v
  have final : Function.update (prefixed [.factor,.duplicate] tmp.reverse (mulTapes x d scan a c tmp rev next out)) .temp [] =
      mulTapes (tmp.reverse++x) d scan a (tmp.reverse++c) [] rev next out := by funext k; cases k <;> rfl
  change Within _ _ _ ⟨_,Function.update (prefixed [.factor,.duplicate] tmp.reverse (mulTapes x d scan a c tmp rev next out)) .temp []⟩ at run
  rw [final] at run; exact run

private theorem save_sum (x d scan a c tmp rev next out : List Bool) (v : Control Bool) :
    Within (pour .next [.temp]) ⟨v,mulTapes x d scan a c tmp rev next out⟩ (next.length*4+2)
      ⟨packBit none,mulTapes x d scan a c (next.reverse++tmp) rev [] out⟩ := by
  have run := pour_stack_execution MulSlot.next [.temp] (by decide) (by decide) (mulTapes x d scan a c tmp rev next out) v
  have final : Function.update (prefixed [.temp] next.reverse (mulTapes x d scan a c tmp rev next out)) .next [] =
      mulTapes x d scan a c (next.reverse++tmp) rev [] out := by funext k; cases k <;> rfl
  change Within _ _ _ ⟨_,Function.update (prefixed [.temp] next.reverse (mulTapes x d scan a c tmp rev next out)) .next []⟩ at run
  rw [final] at run; exact run

private theorem restore_sum (x d scan a c tmp rev next out : List Bool) (v : Control Bool) :
    Within (pour .temp [.acc]) ⟨v,mulTapes x d scan a c tmp rev next out⟩ (tmp.length*4+2)
      ⟨packBit none,mulTapes x d scan (tmp.reverse++a) c [] rev next out⟩ := by
  have run := pour_stack_execution MulSlot.temp [.acc] (by decide) (by decide) (mulTapes x d scan a c tmp rev next out) v
  have final : Function.update (prefixed [.acc] tmp.reverse (mulTapes x d scan a c tmp rev next out)) .temp [] =
      mulTapes x d scan (tmp.reverse++a) c [] rev next out := by funext k; cases k <;> rfl
  change Within _ _ _ ⟨_,Function.update (prefixed [.acc] tmp.reverse (mulTapes x d scan a c tmp rev next out)) .temp []⟩ at run
  rw [final] at run; exact run

private theorem reverse_digits (x d scan a c tmp rev next out : List Bool) (v : Control Bool) :
    Within (pour .digits [.scanBits]) ⟨v,mulTapes x d scan a c tmp rev next out⟩ (d.length*4+2)
      ⟨packBit none,mulTapes x [] (d.reverse++scan) a c tmp rev next out⟩ := by
  have run := pour_stack_execution MulSlot.digits [.scanBits] (by decide) (by decide) (mulTapes x d scan a c tmp rev next out) v
  have final : Function.update (prefixed [.scanBits] d.reverse (mulTapes x d scan a c tmp rev next out)) .digits [] =
      mulTapes x [] (d.reverse++scan) a c tmp rev next out := by funext k; cases k <;> rfl
  change Within _ _ _ ⟨_,Function.update (prefixed [.scanBits] d.reverse (mulTapes x d scan a c tmp rev next out)) .digits []⟩ at run
  rw [final] at run; exact run

private theorem save_acc (x d scan a c tmp rev next out : List Bool) (v : Control Bool) :
    Within (pour .acc [.temp]) ⟨v,mulTapes x d scan a c tmp rev next out⟩ (a.length*4+2)
      ⟨packBit none,mulTapes x d scan [] c (a.reverse++tmp) rev next out⟩ := by
  have run := pour_stack_execution MulSlot.acc [.temp] (by decide) (by decide) (mulTapes x d scan a c tmp rev next out) v
  have final : Function.update (prefixed [.temp] a.reverse (mulTapes x d scan a c tmp rev next out)) .acc [] =
      mulTapes x d scan [] c (a.reverse++tmp) rev next out := by funext k; cases k <;> rfl
  change Within _ _ _ ⟨_,Function.update (prefixed [.temp] a.reverse (mulTapes x d scan a c tmp rev next out)) .acc []⟩ at run
  rw [final] at run; exact run

private theorem write_acc (x d scan a c tmp rev next out : List Bool) (v : Control Bool) :
    Within (pour .temp [.output]) ⟨v,mulTapes x d scan a c tmp rev next out⟩ (tmp.length*4+2)
      ⟨packBit none,mulTapes x d scan a c [] rev next (tmp.reverse++out)⟩ := by
  have run := pour_stack_execution MulSlot.temp [.output] (by decide) (by decide) (mulTapes x d scan a c tmp rev next out) v
  have final : Function.update (prefixed [.output] tmp.reverse (mulTapes x d scan a c tmp rev next out)) .temp [] =
      mulTapes x d scan a c [] rev next (tmp.reverse++out) := by funext k; cases k <;> rfl
  change Within _ _ _ ⟨_,Function.update (prefixed [.output] tmp.reverse (mulTapes x d scan a c tmp rev next out)) .temp []⟩ at run
  rw [final] at run; exact run

private theorem add_factor_step (x scan acc out : List Bool) (v : Control Bool) :
    Within addFactor ⟨v,mulTapes x [] scan acc [] [] [] [] out⟩ (40*(x.length+acc.length+1))
      ⟨packBit none,mulTapes x [] scan (sumDigits acc x false) [] [] [] [] out⟩ := by
  let z := sumDigits acc x false
  have p := save_factor x [] scan acc [] [] [] [] out v
  have q := restore_two [] [] scan acc [] x.reverse [] [] out (packBit none)
  have r := register_allocation_execution adderSlots (mulTapes x [] scan acc x [] [] [] out)
    (binary_addition_execution acc x [] false)
  simp only [List.append_nil,add_frame] at r
  have s := save_sum x [] scan [] [] [] [] z out (packBit none)
  have t := restore_sum x [] scan [] [] z.reverse [] [] out (packBit none)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at p q s t
  have run := join p (join q (join ⟨_,le_rfl,r⟩ (join s t)))
  obtain ⟨m,hm,steps⟩ := run
  have size : z.length≤max acc.length x.length+1 := sum_digits_size .. 
  exact ⟨m,by omega,steps⟩

private theorem digit_run (x scan acc out : List Bool) (b : Bool) :
    ∃ v, Within mulDigit ⟨packBit (some b),mulTapes x [] scan acc [] [] [] [] out⟩ (45*(x.length+acc.length+2))
      ⟨v,mulTapes x [] scan (stepProduct x acc b) [] [] [] [] out⟩ := by
  have push := Executes.step (Op.push MulSlot.acc (fun _ : Control Bool => false))
    ⟨packBit (some b),mulTapes x [] scan acc [] [] [] [] out⟩
  have eq : Function.update (mulTapes x [] scan acc [] [] [] [] out) .acc (false::acc)=
      mulTapes x [] scan (false::acc) [] [] [] [] out := by funext k; cases k <;> rfl
  change Executes _ _ 1 ⟨packBit (some b),Function.update (mulTapes x [] scan acc [] [] [] [] out) MulSlot.acc (false::acc)⟩ at push
  rw [eq] at push
  cases b with
  | false => exact ⟨_,3,by omega,.seq push (.no rfl (.step (.load id) _))⟩
  | true =>
    obtain ⟨m,hm,h⟩ := add_factor_step x scan (false::acc) out (packBit (some true))
    refine ⟨_,_,?_,.seq push (.yes rfl h)⟩
    simp only [List.length_cons] at hm; omega

theorem binary_multiplication_execution (x y out : List Bool) (v : Control Bool) :
    Within multiply ⟨v,mulTapes x y [] [] [] [] [] [] out⟩ (500*(x.length+y.length+2)^2)
      ⟨packBit none,mulTapes x [] [] [] [] [] [] [] (productDigits x y++out)⟩ := by
  let data p := mulTapes x [] [] (partialProduct x p) [] [] [] [] out
  have update (p t : List Bool) :
      Function.update (data p) .scanBits t=mulTapes x [] t (partialProduct x p) [] [] [] [] out := by
    funext k; cases k <;> rfl
  let cost := 100*(x.length+y.length+2)
  have loop := fold_stack_execution MulSlot.scanBits packBit (fun v => v.2.1.isSome) (fun _ => rfl)
    mulDigit y.reverse data cost (packBit none) (by
      intro pre b tail cat
      have len : pre.length≤y.length := by have h := congrArg List.length cat; simp at h; omega
      have sz := partial_size x pre
      obtain ⟨flag,m,hm,run⟩ := digit_run x tail (partialProduct x pre) out b
      refine ⟨flag,m,by dsimp [cost]; omega,?_⟩
      rw [update,update]
      simpa only [partialProduct,List.foldl_append,List.foldl_cons,List.foldl_nil] using run)
  rw [update,update] at loop
  have start := reverse_digits x y [] [] [] [] [] [] out v
  let z := productDigits x y
  have rev := save_acc x [] [] z [] [] [] [] out (packBit none)
  have last := write_acc x [] [] [] [] z.reverse [] [] out (packBit none)
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at start rev last loop
  have run := join start (join loop (join rev last))
  obtain ⟨m,hm,steps⟩ := run
  have sz : z.length≤x.length+2*y.length := by simpa [z,productDigits] using partial_size x y.reverse
  refine ⟨m,hm.trans ?_,steps⟩
  dsimp only [cost]; nlinarith only [sz]

end BitArithmetic
end HYM072
