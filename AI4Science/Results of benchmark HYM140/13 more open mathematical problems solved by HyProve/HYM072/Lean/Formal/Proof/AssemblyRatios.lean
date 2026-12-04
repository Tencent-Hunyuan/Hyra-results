import Formal.AssemblyTotals
import Formal.Proof.AssemblyTotals
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

private def represents (x : RatioExpr I) (v : I → ℕ) (q : ℚ) := 0<x.den.eval v ∧ x.eval v=q
private theorem nat_rep (x : WordExpr I) (v : I → ℕ) : represents (.ofWord x) v (x.eval v) := by
  refine ⟨?_,ratio_expression_natural _ _⟩
  change 0<(WordExpr.numeral 1).eval v; rw [numeral_eval]; decide
private theorem mul_rep {x y : RatioExpr I} {v : I → ℕ} {a b : ℚ} (hx : represents x v a) (hy : represents y v b) :
    represents (x.mul y) v (a*b) := ⟨Nat.mul_pos hx.1 hy.1,(ratio_expression_product _ _ _).trans (congrArg₂ (·*·) hx.2 hy.2)⟩
private theorem add_rep {x y : RatioExpr I} {v : I → ℕ} {a b : ℚ} (hx : represents x v a) (hy : represents y v b) :
    represents (x.add y) v (a+b) := ⟨Nat.mul_pos hx.1 hy.1,(ratio_expression_addition _ _ _ hx.1 hy.1).trans (congrArg₂ (·+·) hx.2 hy.2)⟩

theorem assembled_affine_words (z : OccWire) (b : Bank) (basics : ∀ i : Basic,b (key i)=collected z (key i))
    (scale : value (b (workKey .k))=countK z) (tiles : ∀ t,tileValues (tileView b t) t (countK z) (outerExp z)) :
    let v := vbank b; let K := countK z; let k := outerExp z; let α := chainAlpha (chainScale K)
    (0<shiftRatio.den.eval v ∧ shiftRatio.eval v=correction K k z.2.1.length z.2.2.1.length) ∧
    (0<alphaRatio.den.eval v ∧ alphaRatio.eval v=α) ∧ (0<errorRatio.den.eval v ∧ errorRatio.eval v=α*sourceGap z/16) := by
  let v := vbank b; let K := countK z; let k := outerExp z
  let sk : RatioExpr R := .ofWord (.input (work .k))
  let m : RatioExpr R := .ofWord (.input (atKey .singles))
  let M : RatioExpr R := .ofWord (.input (atKey .pairs))
  obtain ⟨ds,_,mVal,MVal,g,kVal,_⟩ := argument_values z b basics
  have skSpec : represents sk v (K:ℚ) := ⟨(nat_rep _ _).1,kVal.trans (congrArg (fun x : ℕ => (x:ℚ)) scale)⟩
  have mSpec : represents m v (z.2.1.length:ℚ) := ⟨(nat_rep _ _).1,mVal⟩
  have MSpec : represents M v (z.2.2.1.length:ℚ) := ⟨(nat_rep _ _).1,MVal⟩
  let xs := fun i : Fin 8 => if i=0 then sk else M
  have den (i : Fin 8) : 0<(xs i).den.eval v := by unfold xs; split_ifs; exact skSpec.1; exact MSpec.1
  have chain := compiled_rational_formula xs v den chainShiftFormula
  have shift : represents (formulaWords xs chainShiftFormula) v ((z.2.2.1.length:ℚ)*chainChi (chainScale K)) := by
    refine ⟨chain.1,chain.2.trans ?_⟩
    simp [xs,chainShiftFormula,OffsetFormula.value,OffsetFormula.div,OffsetFormula.sub,OffsetFormula.sq,skSpec.2,MSpec.2,
      chainChi,chainScale,div_eq_mul_inv] <;> ring <;> simp
  have off (t : Kind) : represents (offsetFor t) v (tilePort K k t).offset := ⟨(tiles t).2.2.2.1,(tiles t).2.2.2.2⟩
  have two : represents (RatioExpr.ofWord (WordExpr.numeral 2)) v 2 := by simpa only [numeral_eval,Nat.cast_ofNat] using nat_rep (WordExpr.numeral 2) v
  have total := add_rep (add_rep (mul_rep mSpec (off .single))
    (mul_rep MSpec (add_rep (add_rep (mul_rep (mul_rep two skSpec) (off .clamp)) (off .left)) (off .right)))) shift
  have α := parameter_words (fun _ => sk) v (fun _ => skSpec.1) K skSpec.2 false .single
  have alpha : represents alphaRatio v (chainAlpha (chainScale K)) := α
  have gap : represents gapRatio v (sourceGap z) := ⟨ds 3,g⟩
  have divisor := nat_rep (WordExpr.numeral 16) v
  have inv := reciprocal_words (RatioExpr.ofWord (WordExpr.numeral 16)) v divisor.1
  have six : represents (RatioExpr.ofWord (WordExpr.numeral 16)).reciprocal v (16:ℚ)⁻¹ := by
    refine ⟨inv.1,inv.2.trans ?_⟩; rw [divisor.2,numeral_eval]; norm_num
  have hv := mul_rep (mul_rep alpha gap) six
  refine ⟨⟨total.1,total.2.trans ?_⟩,alpha,⟨hv.1,hv.2.trans (div_eq_mul_inv ..).symm⟩⟩
  simp [correction,totalByKind,nsmul_eq_mul,Nat.cast_mul,K,k]; ring

theorem assembled_scalar (K : ℕ) (ep : ℚ) (hK : 20≤K) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    assemblyOffset K ep w u v=correction K (tolerancePower (200/(ep/(K+1)))) m M := by
  let k := tolerancePower (200/(ep/(K+1)))
  let ps := (assemblyRequests K w u v).map (fieldUse (ep/(K+1)))
  have eq : (tilePlan K w u v).map (typedUse K k)=ps := uses_for_plan K _ hK w u v
  have off := (batch_graph_resources (chainGraph u v) ps).2.2
  unfold assemblyOffset assembleOccurrences
  change (applyPorts (chainGraph u v) ps).offset+_=_
  rw [off,←eq,List.map_map]
  exact congrArg (fun q : ℚ => q+M*chainChi (chainScale K)) (tile_plan_total (fun t => (tilePort K k t).offset) K w u v)
end HYM072.AssemblyInput
