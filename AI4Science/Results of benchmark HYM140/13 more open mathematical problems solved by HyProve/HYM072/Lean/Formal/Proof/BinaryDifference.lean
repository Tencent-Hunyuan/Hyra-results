import Formal.BinaryDifference
import Formal.Proof.BitArithmetic
import Mathlib.Tactic
namespace HYM072
namespace BitArithmetic
open StackProgram

private theorem single (c a b : Bool) :
    (binaryDifference.emit c a b).toNat+b.toNat+c.toNat=a.toNat+2*(binaryDifference.next c a b).toNat := by
  cases c <;> cases a <;> cases b <;> decide
private theorem value_lt (x : List Bool) : value x < 2^x.length := by
  induction x with
  | nil => decide
  | cons b x ih => cases b <;> simp [value,pow_succ] <;> omega
private theorem length_eq (w : ℕ) (c : Bool) (x y : List Bool) :
    (scanned binaryDifference w c x y).2.length=w := by
  induction w generalizing c x y with
  | zero => rfl
  | succ w ih => simp only [scanned,List.length_cons]; rw [ih]

theorem subtract_digits_value (x y : List Bool) (c : Bool) :
    let r := subtractDigits x y c
    value r.2+value y+c.toNat=value x+2^(max x.length y.length)*r.1.toNat ∧
      (r.1=true ↔ value x<value y+c.toNat) := by
  have gen (w : ℕ) (x y : List Bool) (c : Bool) (hx : x.length≤w) (hy : y.length≤w) :
      let r := scanned binaryDifference w c x y
      value r.2+value y+c.toNat=value x+2^w*r.1.toNat := by
    induction w generalizing c x y with
    | zero =>
      obtain rfl : x=[] := List.length_eq_zero_iff.mp (by omega)
      obtain rfl : y=[] := List.length_eq_zero_iff.mp (by omega)
      cases c <;> decide
    | succ w ih =>
      let a := x.head?.getD false
      let b := y.head?.getD false
      let nx := binaryDifference.next c a b
      let r := scanned binaryDifference w nx x.tail y.tail
      have step := ih x.tail y.tail nx (by simp; omega) (by simp; omega)
      have val (x : List Bool) : value x=(x.head?.getD false).toNat+2*value x.tail := by cases x <;> rfl
      change (binaryDifference.emit c a b).toNat+2*value r.2+value y+c.toNat=value x+2^(w+1)*r.1.toNat
      rw [val x,val y,pow_succ,mul_assoc,mul_left_comm (2^w)]
      change value r.2+value y.tail+nx.toNat=value x.tail+2^w*r.1.toNat at step
      have h := single c a b; dsimp only [a,b,nx] at *; omega
  let w := max x.length y.length
  let r := subtractDigits x y c
  have v : value r.2+value y+c.toNat=value x+2^w*r.1.toNat := gen w x y c (Nat.le_max_left ..) (Nat.le_max_right ..)
  refine ⟨v,?_⟩
  have bound : value r.2<2^w := (length_eq w c x y) ▸ value_lt r.2
  change r.1=true ↔ _
  cases e : r.1 <;> simp [e] at v ⊢ <;> omega

theorem compare_binary_stacks (x y out : List Bool) :
    let w := max x.length y.length
    let r := subtractDigits x y false
    Executes (scan binaryDifference) ⟨(false,none,none),tapes x y [] out⟩ (5*w+3)
      ⟨(decide (value x<value y),none,none),tapes [] [] r.2.reverse out⟩ := by
  have run := binary_scan_execution binaryDifference x y [] out (false,none,none)
  have b := (subtract_digits_value x y false).2
  have e : (subtractDigits x y false).1=decide (value x<value y) := by
    cases t : (subtractDigits x y false).1 <;> simp_all
  dsimp only
  rw [← e]; simpa [subtractDigits] using run

end BitArithmetic
end HYM072
