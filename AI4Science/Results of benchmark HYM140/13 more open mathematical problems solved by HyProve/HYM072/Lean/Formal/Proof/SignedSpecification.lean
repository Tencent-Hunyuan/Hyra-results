import Formal.SignedSpecification
import Formal.Proof.SignedSemantics
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.SignedTotals
open Encoding WeightSummary WeightedRecords PinRows
theorem signed_records (z : WeightedWire) (p : PauliListing z.1)
    (ff : physicalFields p=valuesOf z.2.1) (bb : physicalBonds p=valuesOf z.2.2.1) : MediatorRecords z p := by
  let d := scaleAt z
  have hd : 1≤d := Nat.le_max_left .. 
  have nl : p.fields.length=z.2.1.length := by simpa [physicalFields,valuesOf] using congrArg List.length ff
  have ml := (signed_parameters z p ff bb).1
  have field (i : ℕ) (h : i<p.fields.length) :
      (p.fields[i].1,p.fields[i].2.val)=((z.2.1[i]'(nl ▸ h)).1.value,(z.2.1[i]'(nl ▸ h)).2) := by
    simpa only [physicalFields,valuesOf,List.getElem_map] using List.getElem_of_eq ff (i:=i) (by simpa [physicalFields] using h)
  have bond (i : ℕ) (h : i<p.bonds.length) :
      (p.bonds[i].1,p.bonds[i].2.first.val,p.bonds[i].2.second.val)=
        ((z.2.2.1[i]'(ml ▸ h)).1.value,(z.2.2.1[i]'(ml ▸ h)).2) := by
    simpa only [physicalBonds,valuesOf,List.getElem_map] using List.getElem_of_eq bb (i:=i) (by simpa [physicalBonds] using h)
  have q (k : Kind) (i : ℕ) (e : Entry) := row_weight k z.1 i (scaleAt z) e hd
  dsimp only [MediatorRecords]
  refine ⟨by change z.1+z.2.2.1.length+inputSize z=_; rw [ml],?_,?_⟩
  · simp only [signedOutput,singlesOf,valuesOf,physicalFields,PauliListing.pad,antiferroListing,
      List.map_append,List.map_map,Function.comp_def,List.map_ofFn,Fin.val_castAdd,Fin.val_natAdd]
    apply congrArg₂ List.append
    · apply List.ext_getElem
      · simp [rowList,Kind.inputPair,fieldsIn,liftedSingles,nl]
      · intro i h t
        have h' : i<p.fields.length := by simpa using t
        obtain ⟨w,u⟩ := Prod.mk.inj (field i h')
        simp only [rowList,Kind.inputPair,Bool.false_eq_true,ite_false,List.getElem_map,List.getElem_mapIdx,fieldsIn,liftedSingles,
          q,weightValue,w,u]; rfl
    · apply List.ext_getElem
      · simp [rowList,Kind.inputPair,ml]
      · intro i h t
        have h' : i<p.bonds.length := by simpa using t
        have w := congrArg Prod.fst (bond i h')
        simp only [rowList,Kind.inputPair,ite_true,List.getElem_map,List.getElem_mapIdx,List.getElem_ofFn,q,weightValue,
          negativeWeight,List.get_eq_getElem] at w ⊢
        rw [w]; rfl
  · simp only [signedOutput,valuesOf,physicalBonds,PauliListing.pad,antiferroListing,List.map_append,List.map_map,
      Function.comp_def,List.map_ofFn,leftPair,crossPair,Fin.val_castAdd,Fin.val_natAdd]
    apply congrArg₂ List.append
    · apply congrArg₂ List.append
      · apply List.ext_getElem
        · simp [rowList,Kind.inputPair,ml]
        · intro i h t
          have h' : i<p.bonds.length := by simpa using t
          obtain ⟨w,v⟩ := Prod.mk.inj (bond i h')
          simp only [rowList,Kind.inputPair,ite_true,List.getElem_map,List.getElem_mapIdx,q,weightValue,w]
          exact congrArg (fun uv => (max (z.2.2.1[i]'(ml ▸ h')).1.value 0,uv)) v.symm
      · apply List.ext_getElem
        · simp [rowList,Kind.inputPair,ml]
        · intro i h t
          have h' : i<p.bonds.length := by simpa using t
          obtain ⟨w,v⟩ := Prod.mk.inj (bond i h')
          have u := congrArg Prod.fst v
          simp only [rowList,Kind.inputPair,ite_true,List.getElem_map,List.getElem_mapIdx,List.getElem_ofFn,q,weightValue,
            negativeWeight,List.get_eq_getElem,w]
          dsimp only at u; simp only [Kind.record]; rw [u]
    · apply List.ext_getElem
      · simp [rowList,Kind.inputPair,ml]
      · intro i h t
        have h' : i<p.bonds.length := by simpa using t
        obtain ⟨w,v⟩ := Prod.mk.inj (bond i h')
        have u := congrArg Prod.snd v
        simp only [rowList,Kind.inputPair,ite_true,List.getElem_map,List.getElem_mapIdx,List.getElem_ofFn,q,weightValue,
          negativeWeight,List.get_eq_getElem,w]
        dsimp only at u; simp only [Kind.record]; rw [u]
end HYM072.SignedTotals
