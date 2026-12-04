import Formal.DenseSemantics
import Formal.Proof.DensePacket
import Formal.Proof.SignedSemantics
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.DenseRows
open Encoding WeightSummary WeightedRecords PinRows Matrix
theorem anchor_listing_energy (z : TIMWire) :
    matrixGround ((logicalListing z).matrixWith negativeX)=z.energy := by
  let p := timListing (anchorJ z.bond z.longitudinal) (anchorT z.transverse)
  have eq := (reindex_ground (anchorSplit z.1) _ (tim_herm (anchorJ z.bond z.longitudinal) (anchorT z.transverse))).symm
  rw [rational_anchored_coordinates,eliminate_longitudinal_fields] at eq
  have phys : matrixGround (p.matrixWith negativeX)=z.energy := (tim_listing_gauge _ _).2.trans eq
  rw [←phys]; congr 1
  have flatten (f : Fin (z.1*z.1)→QMatrix (z.1+1)) : (∑ k,f k)=∑ i : Fin z.1,∑ j : Fin z.1,f (finProdFinEquiv (i,j)) := by
    rw [←finProdFinEquiv.sum_comp f,Fintype.sum_prod_type]
  change _+_=((gaugeFields (anchorT z.transverse)).map _).sum+(timListing _ _).diagonalPart
  rw [gauge_field_sum,bond_sum]
  apply congrArg₂ (·+·)
  · simp [logicalListing,List.map_ofFn,List.sum_ofFn,negativeX,Fin.sum_univ_succ,anchorT]
  · simp only [PauliListing.diagonalPart,logicalListing,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
      Fin.sum_univ_succ,anchorJ,Fin.cases_zero,Fin.cases_succ,lt_irrefl,ite_false,zero_add,Fin.succ_pos,ite_true,
      Fin.not_lt_zero,Fin.succ_lt_succ_iff]
    unfold anchorEdge
    congr 1
    rw [flatten]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    by_cases h : i<j <;> simp [matrixTerm,matrixEdge,h]

theorem dense_records (z : Input) :
    let p := (logicalListing z.val).pad (input z).length
    valuesOf (denseOutput z.val).2.1=physicalFields p ∧ valuesOf (denseOutput z.val).2.2.1=physicalBonds p := by
  let v := z.val
  have t : v.2.1.length=v.1 := z.property.1
  have l : v.2.2.1.length=v.1 := z.property.2.1
  have m : v.2.2.2.1.length=v.1*v.1 := z.property.2.2
  have ab (q : Fraction) : (⟨false,q.numerator,q.denominator,q.positive⟩ : Fraction).value=|q.value| := by
    obtain ⟨s,a,b,h⟩ := q
    have pos : (0:ℚ)≤(a:ℚ)/b := by positivity
    cases s <;> simp [Fraction.value,neg_div,abs_of_nonneg pos]
  have index (xs : List Fraction) (i : ℕ) (h : i<xs.length) : readTIMValue xs i=xs[i].value := by
    simp [readTIMValue,List.getElem?_eq_getElem h]
  change valuesOf (asField (trans v))=physicalFields ((logicalListing v).pad _) ∧
    valuesOf (long v++mat v)=physicalBonds ((logicalListing v).pad _)
  constructor
  · apply List.ext_getElem
    · simp [valuesOf,asField,trans,physicalFields,PauliListing.pad,logicalListing,t]
    · intro i h a
      have hi : i<v.2.1.length := by simpa [valuesOf,asField,trans] using h
      simp only [valuesOf,asField,trans,physicalFields,PauliListing.pad,logicalListing,List.getElem_map,List.getElem_ofFn,
        List.getElem_mapIdx,Section.record,ab,TIMWire.transverse,index _ _ hi,Fin.val_succ,Fin.val_castAdd]
  · simp only [valuesOf,physicalBonds,PauliListing.pad,logicalListing,List.map_append,List.map_map,Function.comp_def,leftPair,Fin.val_castAdd]
    apply congrArg₂ List.append
    · apply List.ext_getElem
      · simp [long,l]
      · intro i h a
        have hi : i<v.2.2.1.length := by simpa [long] using h
        simp only [long,List.getElem_map,List.getElem_mapIdx,List.getElem_ofFn,Section.record,TIMWire.longitudinal,index _ _ hi,anchorEdge,
          Fin.val_zero,Fin.val_succ]
    · apply List.ext_getElem
      · simp [mat,m]
      · intro i h a
        have hi : i<v.2.2.2.1.length := by simpa [mat] using h
        have ix : i<v.1*v.1 := m ▸ hi
        let k : Fin (v.1*v.1) := ⟨i,ix⟩
        let u := (finProdFinEquiv.symm k).1; let j := (finProdFinEquiv.symm k).2
        have uu : u.val=i/v.1 := rfl; have jj : j.val=i%v.1 := rfl
        have row : u.val*v.1+j.val=i := by rw [uu,jj,Nat.mul_comm]; exact Nat.div_add_mod .. 
        have read : v.bond u j=v.2.2.2.1[i].value := by unfold TIMWire.bond; rw [row]; exact index _ _ hi
        simp only [mat,List.getElem_map,List.getElem_mapIdx,List.getElem_ofFn]
        change ((Section.matrix.record v.1 i v.2.2.2.1[i]).1.value,(Section.matrix.record v.1 i v.2.2.2.1[i]).2)=
          ((matrixTerm v.bond k).1,(matrixTerm v.bond k).2.first.val,(matrixTerm v.bond k).2.second.val)
        change _=(if u<j then v.bond u j else 0,(matrixEdge u j).first.val,(matrixEdge u j).second.val)
        by_cases cmp : u<j
        · have lt : i/v.1 < i%v.1 := by rw [←uu,←jj]; exact cmp
          simp [Section.record,lt,cmp,matrixEdge,read,uu,jj,Fraction.value]
        · have lt : ¬i/v.1 < i%v.1 := by rw [←uu,←jj]; exact cmp
          simp [Section.record,lt,cmp,matrixEdge,anchorEdge,uu,jj,Fraction.value]

theorem dense_anchoring_exact (z : Input) : transverseEnergy (denseOutput z.val)=z.val.energy := by
  obtain ⟨f,b⟩ := dense_records z
  rw [SignedTotals.represented_transverse (denseOutput z.val) ((logicalListing z.val).pad (input z).length) rfl f b,
    SignedTotals.negativeX_padding_ground,anchor_listing_energy]
end HYM072.DenseRows
