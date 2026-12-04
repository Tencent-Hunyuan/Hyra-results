import Formal.GeneralTIM
import Formal.Proof.Longitudinal
import Formal.Proof.IsingTransfer
import Mathlib.Tactic
namespace HYM072
open Matrix Encoding
open scoped Kronecker

theorem gauge_field_sum {n : ℕ} (t : Fin n→ℚ) :
    ((gaugeFields t).map (fun z => (z.1:ℝ) • negativeX z.2)).sum=
      ∑ i, -((|t i|:ℚ):ℝ) • pauliX i := by
  have remove (l : List (ℚ × Fin n)) : ((l.filter (fun z => z.1≠0)).map
      (fun z => (z.1:ℝ) • negativeX z.2)).sum=(l.map (fun z => (z.1:ℝ) • negativeX z.2)).sum := by
    induction l with
    | nil => rfl
    | cons z l ih => by_cases h : z.1=0 <;> simp_all [List.filter_cons]
  rw [gaugeFields,remove,List.map_ofFn,List.sum_ofFn]
  simp [Function.comp_def,negativeX]

theorem bond_sum {n : ℕ} (J : Fin n→Fin n→ℚ) (t : Fin n→ℚ) :
    (timListing J t).diagonalPart=∑ u,∑ v, if u<v then (J u v:ℝ) • localZZ u v else 0 := by
  have flatten {α β : Type} [AddMonoid β] (l : List (List α)) (f : α→β) :
      (l.flatten.map f).sum=(l.map (fun s => (s.map f).sum)).sum := by
    induction l with | nil => rfl | cons a l ih => simp [Function.comp_def]
  simp only [PauliListing.diagonalPart,timListing,timBonds,flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
  split_ifs <;> simp

theorem tim_herm {n : ℕ} (J : Fin n→Fin n→ℚ) (t : Fin n→ℚ) :
    (timEven (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ))).IsHermitian := by
  apply IsHermitian.add
  · rw [← bond_sum J t]; apply listing_diagonal_hermitian
  · apply isSelfAdjoint_sum; intro i _
    have px : (pauliX i).IsHermitian := by have hi : (flipPerm i)⁻¹=flipPerm i := rfl; simp [pauliX,IsHermitian,hi]
    exact px.smul (show IsSelfAdjoint (t i:ℝ) from rfl)

theorem tim_listing_gauge {n : ℕ} (J : Fin n→Fin n→ℚ) (t : Fin n→ℚ) :
    (∀ z∈(timListing J t).fields,0≤z.1) ∧
    matrixGround ((timListing J t).matrixWith negativeX)=
      matrixGround (timEven (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ))) := by
  constructor
  · intro z h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp h).1
    exact abs_nonneg _
  · obtain ⟨un,rev,dg,xx⟩ := transverse_sign_gauge t
    have same := ground_unitary_coordinates _ un rev _ (tim_herm J t)
    rw [← same]; congr 1
    simp only [PauliListing.matrixWith,bond_sum,timListing,gauge_field_sum,timEven,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul,xx]
    rw [add_comm]
    congr 1
    rw [show ({ fields := gaugeFields t, bonds := timBonds J } : PauliListing n).diagonalPart = _ from bond_sum J t]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    split_ifs
    · simp only [Matrix.mul_smul,Matrix.smul_mul,localZZ,dg]
    · simp

private theorem anchor_x {n : ℕ} (i : Fin n) :
    reindex (anchorSplit n) (anchorSplit n) (pauliX i.succ)=(1 : Matrix Bool Bool ℂ) ⊗ₖ pauliX i := by
  let e := anchorSplit n
  have px {k : ℕ} (j : Fin k) (x y : Config k) :
      pauliX j x y=if flipBit j x=y then 1 else 0 := by
    simp [pauliX,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,flipPerm,eq_comm]
  have flip (a : Bool) (x : Config n) : flipBit i.succ (e.symm (a,x))=e.symm (a,flipBit i x) := by
    funext j; refine Fin.cases ?_ (fun j => ?_) j
    · simp [e,anchorSplit,Fin.consEquiv,flipBit,Ne.symm (Fin.succ_ne_zero i)]
    · by_cases h : j=i <;> simp [e,anchorSplit,Fin.consEquiv,flipBit,h]
  ext ⟨a,x⟩ ⟨b,y⟩
  change pauliX i.succ (e.symm (a,x)) (e.symm (b,y))=_
  rw [px,flip]; simp [px,kronecker_apply,one_apply]
  split_ifs <;> simp_all

private theorem anchor_zz {n : ℕ} (i j : Fin n) :
    reindex (anchorSplit n) (anchorSplit n) (localZZ i.succ j.succ)=
      (1 : Matrix Bool Bool ℂ) ⊗ₖ localZZ i j := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [reindex_apply,localZZ,diagonal_apply,kronecker_apply,one_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases ha : a=b <;> by_cases hx : x=y <;> simp [ha,hx,zSign,anchorSplit,Fin.consEquiv]

private theorem anchor_z {n : ℕ} (i : Fin n) :
    reindex (anchorSplit n) (anchorSplit n) (localZZ 0 i.succ)=ancillaZ ⊗ₖ pauliZ i := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [reindex_apply,localZZ,pauliZ,diagonal_apply,kronecker_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases ha : a=b <;> by_cases hx : x=y <;> simp [ha,hx,zSign,anchorSplit,Fin.consEquiv,ancillaZ]
  cases b <;> simp [spinSign]

theorem rational_anchored_coordinates {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) :
    reindex (anchorSplit n) (anchorSplit n)
      (timEven (fun i j => (anchorJ J g i j:ℝ)) (fun i => (anchorT t i:ℝ)))=
      anchoredTIM (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ)) (fun i => (g i:ℝ)) := by
  let F := reindexAlgEquiv ℂ ℂ (anchorSplit n)
  have scalar (c : ℝ) (A : QMatrix (n+1)) : F (c • A)=c • F A := rfl
  change F _=_
  simp only [timEven,map_add,map_sum,Fin.sum_univ_succ,anchorJ,anchorT,Fin.cases_zero,Fin.cases_succ,
    lt_irrefl,ite_false,Fin.succ_pos,ite_true,Fin.not_lt_zero,Fin.succ_lt_succ_iff,
    Rat.cast_zero,zero_smul,map_zero,zero_add,add_zero,scalar]
  have z (i j : Fin n) : F (if i<j then (J i j:ℝ) • localZZ i.succ j.succ else 0)=
      if i<j then (J i j:ℝ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ localZZ i j) else 0 := by
    split_ifs
    · rw [scalar]; exact congrArg _ (anchor_zz i j)
    · exact map_zero F
  simp only [z,anchoredTIM,timEven,show ∀ i : Fin n,F (pauliX i.succ)=_ from anchor_x,
    show ∀ i : Fin n,F (localZZ 0 i.succ)=_ from anchor_z]
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [kronecker_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,Finset.mul_sum,mul_add]
  have term (i j : Fin n) :
      (if i<j then (J i j:ℝ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ localZZ i j) else 0) (a,x) (b,y)=
      (1 : Matrix Bool Bool ℂ) a b * (if i<j then (J i j:ℝ) • localZZ i j else 0) x y := by
    split_ifs <;> simp [Complex.real_smul,kronecker_apply] <;> ring
  simp only [term,Complex.real_smul,Prod.fst,Prod.snd,mul_left_comm,mul_assoc]; abel

theorem general_TIM_to_weighted {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (a b : ℚ) (ab : a<b) :
    let z := generalTIMToWeighted J t g a b
    let E := matrixGround (timEven (fun i j => (J i j:ℝ)) (fun i => (t i:ℝ))+timLongitudinal (fun i => (g i:ℝ)))
    weightedField.decode (weightedField.write z)=some z ∧
    (E≤a → weightedEnergy z≤z.2.2.2.1.value) ∧ ((b:ℝ)≤E → (z.2.2.2.2.value:ℝ)≤weightedEnergy z) ∧
    3/8*(b-a)≤z.2.2.2.2.value-z.2.2.2.1.value ∧
    (∀ q u,(q,u)∈z.2.1 → u<z.1 ∧ 0≤q.value) ∧
    ∀ q u v,(q,(u,v))∈z.2.2.1 → u<z.1 ∧ v<z.1 ∧ u≠v ∧ 0≤q.value := by
  obtain ⟨pos,gauge⟩ := tim_listing_gauge (anchorJ J g) (anchorT t)
  have eq := (reindex_ground (anchorSplit n) _ (tim_herm (anchorJ J g) (anchorT t))).symm
  rw [rational_anchored_coordinates,eliminate_longitudinal_fields] at eq
  have transfer := signed_to_weighted_transfer (timListing (anchorJ J g) (anchorT t)) a b ab pos
  dsimp only at transfer
  rw [gauge,eq] at transfer; exact transfer
end HYM072
