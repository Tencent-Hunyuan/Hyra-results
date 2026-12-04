import Formal.SignedSemantics
import Formal.Proof.SignedPacket
import Formal.Proof.PinSemantics
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Matrix
open scoped Kronecker

theorem represented_transverse (z : WeightedWire) {n : ℕ} (p : PauliListing n) (size : z.1=n)
    (single : valuesOf z.2.1=physicalFields p) (pair : valuesOf z.2.2.1=physicalBonds p) :
    transverseEnergy z=matrixGround (p.matrixWith negativeX) := by
  obtain ⟨m,xs,es,a,b⟩ := z; dsimp only at size; subst m
  let f : ℚ×ℕ→Option (ℚ×Fin n) := fun (q,u) => if h : u<n then some (q,⟨u,h⟩) else none
  let g : ℚ×EdgeLabel→Option (ℚ×WitnessPair (Fin n)) := fun (q,u,v) =>
    if h : u<n ∧ v<n ∧ u≠v then some (q,⟨⟨u,h.1⟩,⟨v,h.2.1⟩,fun e => h.2.2 (congrArg Fin.val e)⟩) else none
  have ff : indexedFields n xs=(valuesOf xs).filterMap f := by simp [indexedFields,valuesOf,List.filterMap_map,f,Function.comp_def]
  have gg : indexedBonds n es=(valuesOf es).filterMap g := by simp [indexedBonds,valuesOf,List.filterMap_map,g,Function.comp_def]
  have fields : (physicalFields p).filterMap f=p.fields := by simp [physicalFields,f,List.filterMap_map,Function.comp_def]
  have bonds : (physicalBonds p).filterMap g=p.bonds := by
    simp only [physicalBonds,List.filterMap_map,Function.comp_def]
    have ident (e : ℚ×WitnessPair (Fin n)) : g (e.1,e.2.first.val,e.2.second.val)=some e := by
      have h : e.2.first.val<n ∧ e.2.second.val<n ∧ e.2.first.val≠e.2.second.val :=
        ⟨e.2.first.isLt,e.2.second.isLt,fun h => e.2.distinct (Fin.ext h)⟩
      simp [g,h]
    simp only [ident,List.filterMap_some]
  rw [single,fields] at ff; rw [pair,bonds] at gg
  simp only [transverseEnergy,sourceListing,ff,gg]

theorem negativeX_padding_ground {n : ℕ} (p : PauliListing n) (k : ℕ) :
    matrixGround ((p.pad k).matrixWith negativeX)=matrixGround (p.matrixWith negativeX) := by
  have hx (i : Fin n) : (negativeX i).IsHermitian := by
    have hi : (flipPerm i)⁻¹=flipPerm i := rfl
    simp [negativeX,IsHermitian,pauliX,hi]
  have h := pauli_listing_hermitian p _ hx
  have embed (A : QMatrix n) (ha : A.IsHermitian) : matrixGround (padMatrix k A)=matrixGround A := by
    rw [padMatrix,reindex_ground,isolated_register _ ha]
    simp [IsHermitian,conjTranspose_kronecker,ha.eq]
  rw [←embed _ h]
  congr 1
  have xx (u : Fin n) : negativeX (u.castAdd k)=padMatrix k (negativeX u) := by
    ext x y
    obtain ⟨⟨x,i⟩,rfl⟩ := (Fin.appendEquiv n k).surjective x
    obtain ⟨⟨y,j⟩,rfl⟩ := (Fin.appendEquiv n k).surjective y
    have eq := congrFun (congrFun (split_left_paulis (m:=k) u).1 (x,i)) (y,j)
    simpa [negativeX,padMatrix,splitMatrix,kronecker_apply] using congrArg Neg.neg eq
  have zz (e : WitnessPair (Fin n)) : localZZ (leftPair k e).first (leftPair k e).second=padMatrix k (localZZ e.first e.second) :=
    term_padding k (.zz e.first e.second e.distinct)
  simp only [PauliListing.matrixWith,PauliListing.diagonalPart,PauliListing.pad,List.map_map,list_sum_indices,Function.comp_apply,xx,zz]
  ext x y
  obtain ⟨⟨x,i⟩,rfl⟩ := (Fin.appendEquiv n k).surjective x
  obtain ⟨⟨y,j⟩,rfl⟩ := (Fin.appendEquiv n k).surjective y
  simp only [Equiv.symm_apply_apply,Prod.fst,Prod.snd,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,padMatrix,reindex_apply,submatrix_apply,kronecker_apply,Finset.sum_mul,add_mul,Complex.real_smul,mul_assoc]

theorem row_weight (k : Kind) (n j d : ℕ) (e : Entry) (hd : 1≤d) :
    (k.record n d j e).1.value=weightValue k e.1.value d := by
  obtain ⟨⟨s,a,b,hb⟩,u,v⟩ := e
  have ge : 1≤d*d := by simpa using Nat.mul_le_mul hd hd
  have hx : (0:ℚ)≤(a:ℚ)/b := by positivity
  cases k <;> cases s <;> simp [Kind.record,weightValue,isingField,isingCoupling,Fraction.value,Kind.factor,
    Nat.cast_sub ge,neg_div,hx,abs_of_nonneg hx] <;> ring

theorem signed_parameters (z : WeightedWire) (p : PauliListing z.1) (ff : physicalFields p=valuesOf z.2.1)
    (bb : physicalBonds p=valuesOf z.2.2.1) :
    p.bonds.length=z.2.2.1.length ∧ scaleAt z=signedScale p.bonds.length (isingBudget p) (WeightSummary.gap z) ∧
    shiftedAt z=antiferroShift p (scaleAt z) := by
  have len : p.bonds.length=z.2.2.1.length := by simpa [physicalBonds,valuesOf] using congrArg List.length bb
  have sums {α : Type} (l r : List (ℚ×α)) (eq : l=r) (f : ℚ→ℚ) := congrArg (fun t : List (ℚ×α) => (t.map (fun v => f v.1)).sum) eq
  have fs := sums _ _ ff abs; have bs := sums _ _ bb abs; have ns := sums _ _ bb (fun q => max (-q) 0)
  simp only [valuesOf,physicalFields,physicalBonds,List.map_map,Function.comp_def] at fs bs ns
  refine ⟨len,?_,?_⟩
  · simp only [scaleAt,isingBudget,absSum,fs,bs,len]
  · unfold shiftedAt negativeSum antiferroShift
    rw [←ns,list_sum_indices,Finset.sum_mul]
    rfl
end HYM072.SignedTotals
