import Formal.PinSemantics
import Formal.Proof.PositiveTIM
import Formal.Proof.TIMPromise
import Formal.Proof.PinArithmetic
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PinRows
open Encoding WeightSummary WeightedRecords PinArithmetic Polynomial
private theorem same_supports {α : Type} {n : ℕ} (f : α→Option (Term n)) (xs ys : List (Fraction × α)) (eq : valuesOf xs=valuesOf ys) :
    weightedSupports f xs=weightedSupports f ys := by
  let lift := fun (x : ℚ × α) => (f x.2).map fun t => (x.1,t)
  have ff (l : List (Fraction × α)) : weightedSupports f l=(valuesOf l).filterMap lift := by
    simp [weightedSupports,valuesOf,List.filterMap_map,Function.comp_def,lift]
  rw [ff,ff,eq]

theorem ground_from_records {n : ℕ} (p : PauliListing n) (xs : List (Fraction × ℕ)) (ps : List (Fraction × EdgeLabel)) (a b : Fraction)
    (single : valuesOf xs=physicalFields p) (pairs : valuesOf ps=physicalBonds p) :
    weightedEnergy (n,xs,ps,a,b)=weightedEnergy (p.wire a.value b.value) := by
  have f : valuesOf xs=valuesOf (p.wire a.value b.value).2.1 := by simpa [valuesOf,PauliListing.wire,physicalFields,List.map_map,Function.comp_def,fractionOf_value] using single
  have e : valuesOf ps=valuesOf (p.wire a.value b.value).2.2.1 := by simpa [valuesOf,PauliListing.wire,physicalBonds,List.map_map,Function.comp_def,fractionOf_value] using pairs
  exact congrArg (fun l => matrixGround (weightedMatrix l))
    (congrArg₂ List.append (same_supports (readLinearSupport n) _ _ f) (same_supports (readPairSupport n) _ _ e))

theorem source_labels (z : WeightedWire)
    (one : ∀ e∈z.2.1,e.2<z.1) (two : ∀ e∈z.2.2.1,e.2.1<z.1 ∧ e.2.2<z.1 ∧ e.2.1≠e.2.2) :
    physicalFields (sourceListing z)=valuesOf z.2.1 ∧ physicalBonds (sourceListing z)=valuesOf z.2.2.1 := by
  obtain ⟨n,xs,ys,a,b⟩ := z
  constructor
  · change (indexedFields n xs).map _=_
    clear two
    dsimp only at one
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      have h := one e List.mem_cons_self
      have tl := ih (fun y hy => one y (List.mem_cons_of_mem _ hy))
      simp only [indexedFields,List.filterMap_cons,h,dite_true,Option.elim_some,List.map_cons] at tl ⊢
      exact congrArg (List.cons _) tl
  · change (indexedBonds n ys).map _=_
    clear one
    dsimp only at two
    induction ys with
    | nil => rfl
    | cons e ys ih =>
      have h := two e List.mem_cons_self
      have tl := ih (fun y hy => two y (List.mem_cons_of_mem _ hy))
      unfold indexedBonds
      rw [List.filterMap_cons]; dsimp only
      rw [dif_pos h]
      exact congrArg (List.cons _) tl

private theorem active_iff (q : Fraction) : 0<q.numerator ↔ q.value≠0 := by
  rcases q with ⟨s,n,d,hd⟩
  have dd : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  cases s <;> simp [Fraction.value,dd,Nat.pos_iff_ne_zero]
private theorem kept_values (z : WeightedWire) :
    valuesOf (keptFields z)=(valuesOf z.2.1).filter (fun x => x.1≠0) := by
  obtain ⟨n,xs,ys,a,b⟩ := z
  change ((singles (liftedSingles xs)).map _).map _=_
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    by_cases pos : 0<e.1.numerator <;> have h := active_iff e.1 <;>
      simp_all [valuesOf,keptFields,fieldsIn,singles,active,liftedSingles,List.filter_cons]

theorem kept_labels (z : WeightedWire) (p : PauliListing z.1) (single : physicalFields p=valuesOf z.2.1) :
    valuesOf (keptFields z)=physicalFields p.dropZeroFields ∧ numActive z=p.dropZeroFields.fields.length := by
  have eq : physicalFields p.dropZeroFields=(physicalFields p).filter (fun x => x.1≠0) := by
    simp [physicalFields,PauliListing.dropZeroFields,List.filter_map,Function.comp_def]
  have val := (kept_values z).trans (by rw [←single,←eq])
  exact ⟨val,by simpa [valuesOf,physicalFields,keptFields,numActive] using congrArg List.length val⟩

theorem pin_records (z : WeightedWire) (p : PauliListing z.1) (L : ℕ)
    (single : physicalFields p=valuesOf z.2.1) (pairs : physicalBonds p=valuesOf z.2.2.1) :
    let y := p.dropZeroFields
    let w := ((pinListing y (weightAt z L)).pad (inputSize z))
    valuesOf (keptFields z++pinFields z.1 (weightAt z L) (numActive z))=physicalFields w ∧
    valuesOf (z.2.2.1++crossBonds z)=physicalBonds w := by
  let y := p.dropZeroFields
  let W := weightAt z L
  obtain ⟨fv,ml⟩ := kept_labels z p single
  change valuesOf (keptFields z)=physicalFields y at fv
  change numActive z=y.fields.length at ml
  constructor
  · simp only [physicalFields,PauliListing.pad,pinListing,List.map_append,List.map_map,Function.comp_def,Fin.val_castAdd,
      List.map_ofFn,Fin.val_natAdd,valuesOf] at fv ⊢
    rw [fv]
    congr 1
    apply List.ext_getElem
    · simp [pinFields,ml,y]
    · intro i hi hj; simp [pinFields,integerField,Fraction.value]
  · change valuesOf (z.2.2.1++crossBonds z)=physicalBonds ((pinListing y W).pad (inputSize z))
    have old : physicalBonds y=physicalBonds p := rfl
    simp only [valuesOf,List.map_append,physicalBonds,PauliListing.pad,pinListing,List.map_map,Function.comp_def,
      List.map_ofFn,leftPair,Fin.val_castAdd,crossPair,Fin.val_natAdd]
    apply congrArg₂ List.append
    · exact pairs.symm
    · apply List.ext_getElem
      · simp [crossBonds,←ml,numActive]
      · intro i h k
        have rng : i<(keptFields z).length := by simpa [crossBonds,keptFields] using h
        have a := List.getElem_of_eq fv (i:=i) (by simpa [valuesOf] using rng)
        simp only [valuesOf,physicalFields,List.getElem_map,Prod.mk.injEq] at a
        simp only [crossBonds,List.getElem_map,List.getElem_mapIdx,List.getElem_ofFn,crossRecord,scaled_fraction_value]
        obtain ⟨w,u⟩ := a
        simp only [keptFields,List.getElem_map] at w u
        rw [w,u]; rfl

end HYM072.PinRows
