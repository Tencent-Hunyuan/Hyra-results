import Formal.AffineFields
import Formal.Proof.FieldWriter
import Mathlib.Tactic

namespace HYM072
namespace BitArithmetic
open Encoding StackProgram

private theorem source (f : J → Fraction) (j : J) :
    let x := fun p : J × FractionPart => value (fractionWords (f p.1) p.2)
    (fractionExpr j).eval x=(f j).value ∧ (fractionExpr j).den.eval x=(f j).denominator := by
  let x := fun p : J × FractionPart => value (fractionWords (f p.1) p.2)
  have eq (n : ℕ) : value (payload n).reverse=n := by rw [word_value_unpack,List.reverse_reverse,unpack_payload]
  have sign : value [(f j).negative]=(f j).negative.toNat := by cases (f j).negative <;> rfl
  exact ⟨ratio_expression_fraction _ _ _ x (f j) sign (eq _) (eq _),eq _⟩

theorem fraction_expression_encoding (r : RatioExpr I) (x : I → Bits)
    (h : 0<r.den.eval (fun i => value (x i))) :
    let v := fun i => value (x i)
    r.layout.write x=(r.toFraction v h).bits ∧ (r.toFraction v h).value=r.eval v := by
  let v := fun i => value (x i)
  constructor
  · simp [RatioExpr.layout,FieldLayout.write,RatioExpr.toFraction,Fraction.bits,List.append_assoc]
  · have e := ratio_expression_fields r v
    simpa [RatioExpr.toFraction,Fraction.value,RatioExpr.signBit,WordExpr.eval,Operation.apply,v] using e

theorem affine_fields_values (f : AffinePort → Fraction) (u : Bool) :
    let x := fun p : AffinePort × FractionPart => value (fractionWords (f p.1) p.2)
    let t := f (if u then .upper else .lower)
    (0<(affineExpr u).den.eval x) ∧
    (affineExpr u).eval x=(f .offset).value+(f .scale).value*t.value+
      (if u then -(f .error).value else (f .error).value) := by
  let x := fun p : AffinePort × FractionPart => value (fractionWords (f p.1) p.2)
  have den (j : AffinePort) : 0<(fractionExpr j).den.eval x := (source f j).2 ▸ (f j).positive
  have val (j : AffinePort) : (fractionExpr j).eval x=(f j).value := (source f j).1
  have da (a b : RatioExpr (AffinePort × FractionPart)) (ha : 0<a.den.eval x) (hb : 0<b.den.eval x) :
      0<(a.add b).den.eval x := Nat.mul_pos ha hb
  have dm (a b : RatioExpr (AffinePort × FractionPart)) (ha : 0<a.den.eval x) (hb : 0<b.den.eval x) :
      0<(a.mul b).den.eval x := Nat.mul_pos ha hb
  let t := fractionExpr (if u then AffinePort.upper else .lower)
  let e := if u then (fractionExpr AffinePort.error).swap else fractionExpr AffinePort.error
  let k := (fractionExpr AffinePort.scale).mul t
  let a := (fractionExpr AffinePort.offset).add k
  have de : 0<e.den.eval x := by cases u <;> exact den _
  have dk : 0<k.den.eval x := dm _ _ (den _) (den _)
  have da' : 0<a.den.eval x := da _ _ (den _) dk
  refine ⟨da _ _ da' de,?_⟩
  change (a.add e).eval x=_
  rw [ratio_expression_addition a e x da' de,show a.eval x=_ from ratio_expression_addition _ k x (den .offset) dk,
    show k.eval x=_ from ratio_expression_product _ t x]
  cases u <;> simp [t,e,ratio_expression_negation,val]

theorem affine_threshold_field_writer :
    ∃ W : FieldWriter (AffinePort × FractionPart) affineLayout.write, ∀ (f : AffinePort → Fraction)
      (out : Bits) (L : ℕ) (h : ∀ p : AffinePort × FractionPart,(fractionWords (f p.1) p.2).length≤L),
    ∃ a b : Fraction,
      a.value=(f .offset).value+(f .scale).value*(f .lower).value+(f .error).value ∧
      b.value=(f .offset).value+(f .scale).value*(f .upper).value-(f .error).value ∧
      Within W.code ⟨packBit none,bank (fun p => fractionWords (f p.1) p.2) out⟩ (W.time.eval L)
        ⟨packBit none,bank (fun p => fractionWords (f p.1) p.2) (a.bits++b.bits++out)⟩ := by
  obtain ⟨W⟩ := field_layout_polynomial affineLayout
  refine ⟨W,?_⟩; intro f out L h
  let x := fun p : AffinePort × FractionPart => fractionWords (f p.1) p.2
  obtain ⟨dl,vl⟩ := affine_fields_values f false
  obtain ⟨du,vu⟩ := affine_fields_values f true
  obtain ⟨fl,el⟩ := fraction_expression_encoding (affineExpr false) x dl
  obtain ⟨fu,eu⟩ := fraction_expression_encoding (affineExpr true) x du
  refine ⟨_,_,el.trans vl,by simpa [sub_eq_add_neg] using eu.trans vu,?_⟩
  have run := W.correct x L h out
  simpa only [affineLayout,FieldLayout.write,fl,fu,List.append_assoc] using run

end BitArithmetic
end HYM072
