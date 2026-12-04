import Formal.BitArithmetic
import Formal.Proof.RegisterProgram
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open StackProgram
private theorem up_l (x y r o a : List Bool) : Function.update (tapes x y r o) .left a=tapes a y r o := by funext k; cases k <;> rfl
private theorem up_r (x y r o a : List Bool) : Function.update (tapes x y r o) .right a=tapes x a r o := by funext k; cases k <;> rfl
private theorem up_s (x y r o a : List Bool) : Function.update (tapes x y r o) .reversed a=tapes x y a o := by funext k; cases k <;> rfl
private theorem up_o (x y r o a : List Bool) : Function.update (tapes x y r o) .output a=tapes x y r a := by funext k; cases k <;> rfl
private theorem get_l (x y r o : List Bool) : tapes x y r o .left=x := rfl
private theorem get_r (x y r o : List Bool) : tapes x y r o .right=y := rfl
private theorem get_s (x y r o : List Bool) : tapes x y r o .reversed=r := rfl
private theorem get_o (x y r o : List Bool) : tapes x y r o .output=o := rfl
attribute [local simp] up_l up_r up_s up_o get_l get_r get_s get_o

private theorem read_step (x y rev out : List Bool) (v : Control S) :
    Executes readPair ⟨v,tapes x y rev out⟩ 2 ⟨(v.1,x.head?,y.head?),tapes x.tail y.tail rev out⟩ := by
  have run := Executes.seq (Executes.step (Op.pop Slot.left (fun (v : Control S) x => (v.1,x,v.2.2))) ⟨v,tapes x y rev out⟩)
    (Executes.step (Op.pop Slot.right (fun (v : Control S) y => (v.1,v.2.1,y))) _)
  simpa [readPair,Op.exec] using run

private theorem digit_step (f : Transducer S) (v : Control S) (x y rev out : List Bool) :
    Executes (emitStep f) ⟨v,tapes x y rev out⟩ 2
      ⟨(f.next v.1 (v.2.1.getD false) (v.2.2.getD false),none,none),
        tapes x y (f.emit v.1 (v.2.1.getD false) (v.2.2.getD false)::rev) out⟩ := by
  have run := Executes.seq (Executes.step
    (Op.push Slot.reversed (fun (v : Control S) => f.emit v.1 (v.2.1.getD false) (v.2.2.getD false))) ⟨v,tapes x y rev out⟩)
    (Executes.step (Op.load (fun (v : Control S) => (f.next v.1 (v.2.1.getD false) (v.2.2.getD false),none,none))) _)
  simpa [emitStep,Op.exec] using run

private theorem scan_loop (f : Transducer S) (w : ℕ) (x y rev out : List Bool) (v : S)
    (width : max x.length y.length=w) :
    let r := scanned f w v x y
    Executes (.loop available (.seq (emitStep f) readPair))
      ⟨(v,x.head?,y.head?),tapes x.tail y.tail rev out⟩ (5*w+1)
      ⟨(r.1,none,none),tapes [] [] (r.2.reverse++rev) out⟩ := by
  induction w generalizing x y rev v with
  | zero =>
    obtain rfl : x=[] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : y=[] := List.length_eq_zero_iff.mp (by omega)
    exact .stop rfl
  | succ w ih =>
    have tail : max x.tail.length y.tail.length=w := by simp; omega
    have present : available (v,x.head?,y.head?)=true := by cases x <;> cases y <;> simp_all [available]
    let a := x.head?.getD false
    let b := y.head?.getD false
    let next := f.next v a b
    let z := f.emit v a b
    have d := digit_step f (v,x.head?,y.head?) x.tail y.tail rev out
    have r := read_step x.tail y.tail (z::rev) out (next,none,none)
    have h := Executes.again present (Executes.seq d r) (ih x.tail y.tail (z::rev) next tail)
    dsimp only
    rw [show 5*(w+1)+1=(2+2+(5*w+1))+1 by omega]
    simpa [scanned,next,z,a,b,List.append_assoc] using h

theorem binary_scan_execution (f : Transducer S) (x y rev out : List Bool) (v : Control S) :
    let w := max x.length y.length
    let r := scanned f w v.1 x y
    Executes (scan f) ⟨v,tapes x y rev out⟩ (5*w+3)
      ⟨(r.1,none,none),tapes [] [] (r.2.reverse++rev) out⟩ := by
  have run := Executes.seq (read_step x y rev out v) (scan_loop f _ x y rev out v.1 rfl)
  dsimp only; rw [show 5*max x.length y.length+3=2+(5*max x.length y.length+1) by omega]; exact run

theorem drain_reverse_execution (xs out : List Bool) (v : Control S) :
    Executes drainReverse ⟨v,tapes [] [] xs out⟩ (3*xs.length+2)
      ⟨(v.1,none,none),tapes [] [] [] (xs.reverse++out)⟩ := by
  let pop : Op Slot (Control S) := .pop .reversed (fun s x => (s.1,x,none))
  let save : Op Slot (Control S) := .push .output (fun s => s.2.1.getD false)
  have read (xs out : List Bool) (v : Control S) := Executes.step pop ⟨v,tapes [] [] xs out⟩
  have loop (xs out : List Bool) (v : S) : Executes (.loop (fun s : Control S => s.2.1.isSome) (.seq (.op save) (.op pop)))
      ⟨(v,xs.head?,none),tapes [] [] xs.tail out⟩ (3*xs.length+1) ⟨(v,none,none),tapes [] [] [] (xs.reverse++out)⟩ := by
    induction xs generalizing out with
    | nil => exact .stop rfl
    | cons a xs ih =>
      have first := Executes.step save ⟨(v,some a,none),tapes [] [] xs out⟩
      have h := read xs (a::out) (v,some a,none)
      simp [save,pop,Op.exec] at first h
      have run := Executes.again (c:=fun s : Control S => s.2.1.isSome) rfl (Executes.seq first h) (ih (a::out))
      rw [show 3*(a::xs).length+1=(1+1+(3*xs.length+1))+1 by simp; omega]
      simpa only [save,pop,List.head?_cons,List.tail_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using run
  have beginRun := read xs out v
  simp only [pop,Op.exec,get_s,up_s] at beginRun
  rw [show 3*xs.length+2=1+(3*xs.length+1) by omega]
  exact Executes.seq beginRun (loop xs out v.1)

theorem scan_length (f : Transducer S) (w : ℕ) (s : S) (x y : List Bool) :
    (scanned f w s x y).2.length=w := by induction w generalizing x y s <;> simp_all [scanned]

private theorem arithmetic_step (c a b : Bool) :
    (binarySum.emit c a b).toNat+2*(binarySum.next c a b).toNat=c.toNat+a.toNat+b.toNat := by
  cases c <;> cases a <;> cases b <;> decide

theorem sum_digits_value (x y : List Bool) (carry : Bool) :
    value (sumDigits x y carry)=value x+value y+carry.toNat := by
  have gen (w : ℕ) (x y : List Bool) (c : Bool) (hx : x.length≤w) (hy : y.length≤w) :
      let r := scanned binarySum w c x y
      value (r.2++(if r.1 then [true] else []))=value x+value y+c.toNat := by
    induction w generalizing x y c with
    | zero =>
      obtain rfl : x=[] := List.length_eq_zero_iff.mp (by omega)
      obtain rfl : y=[] := List.length_eq_zero_iff.mp (by omega)
      cases c <;> rfl
    | succ w ih =>
      let a := x.head?.getD false; let b := y.head?.getD false
      have next := ih x.tail y.tail (binarySum.next c a b) (by simp; omega) (by simp; omega)
      have eq (z : List Bool) : value z=(z.head?.getD false).toNat+2*value z.tail := by cases z <;> rfl
      dsimp only at next ⊢
      let r := scanned binarySum w (binarySum.next c a b) x.tail y.tail
      change (binarySum.emit c a b).toNat+2*value (r.2++(if r.1 then [true] else []))=_
      rw [next,eq x,eq y]
      have dig := arithmetic_step c a b
      dsimp only [a,b] at *; omega
  exact gen _ x y carry (Nat.le_max_left ..) (Nat.le_max_right ..)

theorem binary_addition_execution (x y out : List Bool) (carry : Bool) :
    Executes addition ⟨(carry,none,none),tapes x y [] out⟩ (8*max x.length y.length+8)
      ⟨(false,none,none),tapes [] [] [] (sumDigits x y carry++out)⟩ := by
  let w := max x.length y.length
  let r := scanned binarySum w carry x y
  have scanRun := binary_scan_execution binarySum x y [] out (carry,none,none)
  simp only [List.append_nil] at scanRun
  let check := Program.branch Prod.fst (.op (Op.push Slot.output (fun _ : Control Bool => true))) (.op (.load id))
  have finalBit : Executes check ⟨(r.1,none,none),tapes [] [] r.2.reverse out⟩ 2
      ⟨(r.1,none,none),tapes [] [] r.2.reverse ((if r.1 then [true] else [])++out)⟩ := by
    cases b : r.1 with
    | false => exact .no rfl (.step (.load id) _)
    | true =>
      apply Executes.yes rfl
      simpa [Op.exec] using Executes.step (Op.push Slot.output (fun _ : Control Bool => true)) ⟨(true,none,none),tapes [] [] r.2.reverse out⟩
  have finish := drain_reverse_execution r.2.reverse ((if r.1 then [true] else [])++out) (r.1,none,none)
  rw [List.reverse_reverse,List.length_reverse,show r.2.length=w from scan_length ..] at finish
  have endRun := Executes.step (Op.load (K:=Slot) (fun _ : Control Bool => (false,none,none)))
    ⟨(r.1,none,none),tapes [] [] [] (r.2++((if r.1 then [true] else [])++out))⟩
  have all := Executes.seq scanRun (Executes.seq finalBit (Executes.seq finish endRun))
  dsimp only [Op.exec] at all
  rw [show 8*max x.length y.length+8=(5*w+3)+(2+((3*w+2)+1)) by dsimp only [w]; omega]
  simpa only [addition,check,sumDigits,List.append_assoc,w,r] using all

end BitArithmetic
end HYM072
