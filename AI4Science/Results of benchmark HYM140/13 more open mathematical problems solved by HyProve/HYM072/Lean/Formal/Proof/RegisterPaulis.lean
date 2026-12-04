import Formal.RegisterPaulis
import Formal.Proof.Padding
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
private theorem append_configs {n m : ℕ} (x y : Config n) (a b : Config m) :
    Fin.append x a=Fin.append y b ↔ x=y ∧ a=b := by
  change Fin.appendEquiv n m (x,a)=Fin.appendEquiv n m (y,b) ↔ _; simp
private theorem flip_entry {n : ℕ} (i : Fin n) (x y : Config n) :
    pauliX i x y=if flipBit i x=y then 1 else 0 := by
  simp [pauliX,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,flipPerm,eq_comm]

theorem split_left_paulis {n m : ℕ} (u : Fin n) :
    splitMatrix n m (pauliX (u.castAdd m))=pauliX u ⊗ₖ (1 : QMatrix m) ∧
    splitMatrix n m (pauliZ (u.castAdd m))=pauliZ u ⊗ₖ (1 : QMatrix m) ∧
    splitMatrix n m (localA (u.castAdd m))=localA u ⊗ₖ (1 : QMatrix m) := by
  have flip (x : Config n) (a : Config m) : flipBit (u.castAdd m) (Fin.append x a)=Fin.append (flipBit u x) a := by
    funext i; induction i using Fin.addCases with
    | left i => simp [flipBit]
    | right i =>
      have ne : i.natAdd n≠u.castAdd m := by intro e; have := congrArg Fin.val e; simp at this; omega
      simp [flipBit,ne]
  have xmat : splitMatrix n m (pauliX (u.castAdd m))=pauliX u ⊗ₖ (1 : QMatrix m) := by
    ext ⟨x,a⟩ ⟨y,b⟩
    change pauliX _ (Fin.append x a) (Fin.append y b)=_
    simp only [flip_entry,flip,append_configs,kronecker_apply,one_apply]; split_ifs <;> simp_all
  have zmat : splitMatrix n m (pauliZ (u.castAdd m))=pauliZ u ⊗ₖ (1 : QMatrix m) := by
    ext ⟨x,a⟩ ⟨y,b⟩
    change pauliZ _ (Fin.append x a) (Fin.append y b)=_
    simp only [pauliZ,diagonal_apply,append_configs,kronecker_apply,one_apply,zSign,Fin.append_left]
    split_ifs <;> simp_all
  refine ⟨xmat,zmat,?_⟩
  ext ⟨x,a⟩ ⟨y,b⟩
  have hx := congrFun (congrFun xmat (x,a)) (y,b)
  have hz := congrFun (congrFun zmat (x,a)) (y,b)
  change -_+ (3/4:ℂ)*_=(-_+ (3/4:ℂ)*_)* _
  simp only [splitMatrix,reindex_apply,submatrix_apply,kronecker_apply] at hx hz
  linear_combination -hx+(3/4:ℂ)*hz

theorem split_right_paulis {n m : ℕ} (u : Fin m) :
    splitMatrix n m (pauliX (u.natAdd n))=(1 : QMatrix n) ⊗ₖ pauliX u ∧
    splitMatrix n m (pauliZ (u.natAdd n))=(1 : QMatrix n) ⊗ₖ pauliZ u ∧
    splitMatrix n m (localA (u.natAdd n))=(1 : QMatrix n) ⊗ₖ localA u := by
  have flip (x : Config n) (a : Config m) : flipBit (u.natAdd n) (Fin.append x a)=Fin.append x (flipBit u a) := by
    funext i; induction i using Fin.addCases with
    | right i => simp [flipBit]
    | left i =>
      have ne : i.castAdd m≠u.natAdd n := by intro e; have := congrArg Fin.val e; simp at this; omega
      simp [flipBit,ne]
  have xmat : splitMatrix n m (pauliX (u.natAdd n))=(1 : QMatrix n) ⊗ₖ pauliX u := by
    ext ⟨x,a⟩ ⟨y,b⟩
    change pauliX _ (Fin.append x a) (Fin.append y b)=_
    simp only [flip_entry,flip,append_configs,kronecker_apply,one_apply]; split_ifs <;> simp_all
  have zmat : splitMatrix n m (pauliZ (u.natAdd n))=(1 : QMatrix n) ⊗ₖ pauliZ u := by
    ext ⟨x,a⟩ ⟨y,b⟩
    change pauliZ _ (Fin.append x a) (Fin.append y b)=_
    simp only [pauliZ,diagonal_apply,append_configs,kronecker_apply,one_apply,zSign,Fin.append_right]
    split_ifs <;> simp_all
  refine ⟨xmat,zmat,?_⟩
  ext ⟨x,a⟩ ⟨y,b⟩
  have hx := congrFun (congrFun xmat (x,a)) (y,b)
  have hz := congrFun (congrFun zmat (x,a)) (y,b)
  change -_+ (3/4:ℂ)*_= _*(-_+ (3/4:ℂ)*_)
  simp only [splitMatrix,reindex_apply,submatrix_apply,kronecker_apply] at hx hz
  linear_combination -hx+(3/4:ℂ)*hz

theorem split_ising_couplings {n m : ℕ} (u v : Fin n) (j : Fin m) :
    splitMatrix n m (localZZ (u.castAdd m) (j.natAdd n))=pauliZ u ⊗ₖ pauliZ j ∧
    splitMatrix n m (localZZ (u.castAdd m) (v.castAdd m))=localZZ u v ⊗ₖ (1 : QMatrix m) := by
  constructor <;> ext ⟨x,a⟩ ⟨y,b⟩
  all_goals
    change localZZ _ _ (Fin.append x a) (Fin.append y b)=_
    simp only [pauliZ,localZZ,diagonal_apply,append_configs,kronecker_apply,one_apply,zSign,Fin.append_left,Fin.append_right]
    split_ifs <;> simp_all
end HYM072
