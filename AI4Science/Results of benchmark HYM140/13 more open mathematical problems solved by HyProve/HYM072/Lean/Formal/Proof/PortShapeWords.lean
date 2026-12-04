import Formal.PortShapeWords
import Formal.Proof.RectangleWords
import Formal.Proof.CalibrationMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortEdgeRows
open BitArithmetic RegisterAction Encoding Polynomial

theorem exact_anchor_scale (L : PortLists) (b : ℕ) (pos : 0<b) :
    let a := L.transverse.length
    let p := L.positive.length
    let n := L.negative.length
    portGraphScale L (1/(b:ℚ))=6*a+5*p+22*n+(2*p*b+2) := by
  let a := L.transverse.length; let p := L.positive.length; let n := L.negative.length
  have abs' : 0≤(a:ℚ)*(3/4)+p*((3/4+3/4+9/2+(-11/2))/2)+n*(9/2) := by norm_num; positivity
  unfold portGraphScale mixedPinScale; dsimp only
  rw [abs_of_nonneg abs']
  change ⌈(_:ℚ)⌉₊=_
  have eq : (-(9/2+(-11/2):ℚ)*(↑(a+p+n):ℚ)+(a*(3/4)+p*((3/4+3/4+9/2+(-11/2))/2)+n*(9/2))+
      (a*(5/4)+p*((3/4+3/4-9/2-(-11/2))/2)-n*(-11/2))+p/(1/(b:ℚ))+1)/
      min (3/4-9/2-(-11/2)-5/4) (-2*(-11/2))=↑(6*a+5*p+22*n+(2*p*b+2)) := by
    push_cast; norm_num; ring
  rw [eq,Nat.ceil_natCast]

theorem pin_count_words (n d e : WordExpr I) (v : I → ℕ) (neg : Bool) :
    (pinCopies neg (pinWords n d e)).eval v=if neg then negZCopies (pinZCount (n.eval v) (d.eval v) (e.eval v))
      else posZCopies (pinZCount (n.eval v) (d.eval v) (e.eval v)) := by
  let c := pinWords n d e
  let p := c.pos.eval v; let m := c.neg.eval v
  have val : pinZCount (n.eval v) (d.eval v) (e.eval v)=(p:ℤ)-(m:ℤ) := by
    dsimp [p,m,c,pinWords,WordExpr.eval,Operation.apply,numeral_eval,pinZCount]; push_cast; simp only [numeral_eval]; ring
  have mag : c.magnitude.eval v=((p:ℤ)-m).natAbs := by
    change (p-m)+(m-p)=_; rcases le_total p m with le|le
    · rw [Nat.sub_eq_zero_of_le le,zero_add,←Int.natAbs_neg,neg_sub,←Int.natCast_sub le,Int.natAbs_natCast]
    · rw [Nat.sub_eq_zero_of_le le,add_zero,←Int.natCast_sub le,Int.natAbs_natCast]
  rw [val]
  have h : ((p:ℤ)-m<0) ↔ p<m := by omega
  cases neg
  · change (9+4*(decide (p<m)).toNat)*c.magnitude.eval v=posZCopies _
    rw [mag]; by_cases l : p<m <;> simp [posZCopies,h,l]
  · change (2+(decide (p<m)).toNat)*c.magnitude.eval v=negZCopies _
    rw [mag]; by_cases l : p<m <;> simp [negZCopies,h,l]

theorem shape_word_values (w : ShapeInput I) (v : I → ℕ) (s : PortSettings) (b : ℕ) (pos : 0<b)
    (read : w.matches v s b) :
    let L := portLists s (128*b)
    (shapeWords w).map (fun e => e.eval v)=actualCounts s (128*b) (portGraphScale L (1/(b:ℚ))) := by
  obtain ⟨den,x,z,p,n,prec⟩ := read
  dsimp only
  rw [exact_anchor_scale _ b pos]
  simp [shapeWords,Counts.map,actualCounts,portLists,List.length_append,List.length_replicate,
    pin_count_words,WordExpr.eval,Operation.apply,numeral_eval,den,x,z,p,n,prec,Nat.add_assoc]

end HYM072.PortEdgeRows
