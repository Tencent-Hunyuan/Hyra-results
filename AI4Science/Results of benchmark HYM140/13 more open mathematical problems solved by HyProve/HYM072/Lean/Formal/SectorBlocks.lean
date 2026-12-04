import Formal.MatrixBlocks
namespace HYM072
open Matrix

abbrev Away {I : Type*} (i : I) := {j : I // j≠i}

def sectorCoords (W : Type*) {I : Type*} [DecidableEq I] (i : I) :
    (W ⊕ (W × Away i)) ≃ W × I where
  toFun := Sum.elim (fun x => (x,i)) (fun z => (z.1,z.2.val))
  invFun z := if h : z.2=i then .inl z.1 else .inr (z.1,⟨z.2,h⟩)
  left_inv := by rintro (x|⟨x,j,h⟩) <;> simp_all
  right_inv := by rintro ⟨x,j⟩; by_cases e : j=i <;> simp [e]

noncomputable def sectorLow {W I : Type*} (i : I) (H : Matrix (W × I) (W × I) ℂ) :=
  H.submatrix (fun x => (x,i)) (fun x => (x,i))

noncomputable def sectorHigh {W I : Type*} (i : I) (H : Matrix (W × I) (W × I) ℂ) :=
  H.submatrix (fun x : W × Away i => (x.1,x.2.val)) (fun x : W × Away i => (x.1,x.2.val))

noncomputable def sectorLeak {W I : Type*} (i : I) (H : Matrix (W × I) (W × I) ℂ) :=
  H.submatrix (fun x : W × Away i => (x.1,x.2.val)) (fun x => (x,i))

noncomputable def pinOutside {I : Type*} [DecidableEq I] (i : I) : Matrix I I ℂ :=
  diagonal (fun j => if j=i then 0 else 1)
end HYM072
