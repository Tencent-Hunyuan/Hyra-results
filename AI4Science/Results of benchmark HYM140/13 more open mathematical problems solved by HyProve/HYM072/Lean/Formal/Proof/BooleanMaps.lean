import Formal.BooleanMaps
import Formal.Proof.ScalarMaps
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open BitStreams
theorem enabled_word (B : Format) : Maps (bit.plain B) raw (fun x => if x.1 then B.bits x.2 else []) := by
  apply from_machine _ _ _ _ (stream_machine filterBits none [] [])
  rintro ⟨b,v⟩
  have scan (w : Bits) : transduce filterBits (some b) w=(if b then w else [],[]) := by
    induction w with
    | nil => cases b <;> rfl
    | cons h w ih => cases b <;> simp_all [transduce,filterBits,chun,oneOut,noneOut]
  change result filterBits none [] [] (b::B.bits v)=_
  change (transduce filterBits (some b) (B.bits v)).1++[]++(transduce filterBits (some b) (B.bits v)).2++[]=_
  rw [scan]; simp
theorem not_bit : Maps bit bit (!·) := by
  let T : Trans Unit := ⟨fun _ _ => (),fun _ b => oneOut (!b),fun _ _ => noneOut⟩
  apply from_machine _ _ _ _ (stream_machine T () [] [])
  intro b; rfl

theorem choose {A B : Format} {b : A.Val→Bool} {yes no : A.Val→B.Val}
    (test : Maps A bit b) (left : Maps A B yes) (right : Maps A B no) :
    Maps A B (fun x => if b x then yes x else no x) := by
  have y := compose (join_plain test left) (enabled_word B)
  have n := compose (join_plain (compose test not_bit) right) (enabled_word B)
  apply read_bits
  convert append_maps y n using 1
  funext x; cases h : b x <;> simp [Function.comp_def,h]

theorem raw_tail : Maps raw raw List.tail := by
  apply from_machine _ _ _ _ (stream_machine tailBits false [] [])
  intro w
  have scan (x : Bits) : transduce tailBits true x=(x,[]) := by
    induction x with
    | nil => rfl
    | cons b x ih => change (b::(transduce tailBits true x).1,(transduce tailBits true x).2)=_; rw [ih]
  cases w with
  | nil => rfl
  | cons b w => change (transduce tailBits true w).1++[]++(transduce tailBits true w).2++[]=w; rw [scan]; simp
theorem first_bit (B : Format) : Maps (bit.plain B) bit Prod.fst := by
  let T : Trans Bool := ⟨fun _ _ => true,fun s b => if s then noneOut else oneOut b,fun _ _ => noneOut⟩
  apply from_machine _ _ _ _ (stream_machine T false [] [])
  rintro ⟨b,x⟩
  have scan (w : Bits) : transduce T true w=([],[]) := by
    induction w with
    | nil => rfl
    | cons h w ih => exact ih
  change result _ _ _ _ (b::B.bits x)=[b]
  change (b::(transduce T true (B.bits x)).1)++[]++(transduce T true (B.bits x)).2++[]=[b]
  rw [scan]; rfl
theorem after_bit (B : Format) : Maps (bit.plain B) B Prod.snd := by
  apply read_bits
  have both := compose (as_bits (identity (bit.plain B))) raw_tail
  exact both

theorem less {A : Format} {f g : A.Val→ℕ} (F : Maps A natural f) (G : Maps A natural g) :
    Maps A bit (fun x => decide (f x<g x)) := by
  have val := as_bits (apply_operation BitArithmetic.Operation.lt F G)
  have drop := compose (compose val raw_tail) raw_tail
  apply read_bits
  convert drop using 1
  funext x
  change [decide (f x<g x)]=((Encoding.uint ((decide (f x<g x)).toNat)).tail).tail
  cases decide (f x<g x) <;> decide

end HYM072.PolynomialMaps
