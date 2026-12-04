import Formal.IsingCouplings
import Formal.Proof.WeightedPinSystem
import Formal.Proof.SignedIsing
import Formal.Proof.ClampBasis
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
theorem ising_physical_couplings {n m : ℕ} (T : QMatrix n) (f : Fin m→ℝ) (d : ℝ) (u v : Fin m→Fin n) :
    isingPhysical T f d u v=isingEdges T f d u v := by
  let X : Matrix Bool Bool ℂ := fun a b => if a=b then 0 else 1
  have xx (i : Fin m) := atSite_x i X (fun b => by simp [X]) (fun b => by cases b <;> simp [X])
  have single (i : Fin m) (s : ℝ) : atSite i (isingFibre (f i) d s) =
      (2*f i*d*s) • pauliZ i-(f i*(d^2-1)) • pauliX i := by
    rw [← xx i,← (ancilla_site_paulis i).2]
    ext x y
    simp only [Matrix.smul_apply,Matrix.sub_apply,atSite]
    split_ifs with eq
    · cases a : x i <;> cases b : y i <;>
        norm_num [isingFibre,X,ancillaZ,spinSign,diagonal_apply,Complex.real_smul] <;> push_cast <;> ring
    · simp
  ext ⟨x,a⟩ ⟨y,b⟩
  simp only [isingPhysical,isingEdges,workFibres,isingSites,single,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,kronecker_apply,Matrix.sum_apply,one_apply]
  by_cases eq : x=y
  · subst y; simp only [ite_true,one_mul,Finset.sum_sub_distrib]
    have Z (k : Fin n) : pauliZ k x x=(spinSign (x k):ℂ) := by
      cases h : x k <;> simp [pauliZ,zSign,spinSign,h]
    simp_rw [Z]
    have same (i : Fin m) : (2*f i*d*isingSign (x (u i)) (x (v i))) • pauliZ i a b =
        (f i*d) • (((spinSign (x (u i)):ℂ)+(spinSign (x (v i)):ℂ))*pauliZ i a b) := by
      simp [isingSign,Complex.real_smul]; push_cast; ring
    simp_rw [same]; abel
  · have Z (k : Fin n) : pauliZ k x y=0 := by simp [pauliZ,diagonal_apply,eq]
    simp [eq,Z]

private theorem phase_square {n : ℕ} (t : Fin n→ℚ) (x : Config n) : signPhase t x*signPhase t x=1 := by
  rw [signPhase,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one; intro i _
  split_ifs <;> cases h : x i <;> simp [zSign,h]
private theorem phase_star {n : ℕ} (t : Fin n→ℚ) (x : Config n) : star (signPhase t x)=signPhase t x := by
  change (starRingEnd ℂ) (∏ i,if 0<t i then zSign i x else 1)=_
  rw [map_prod]; unfold signPhase
  apply Finset.prod_congr rfl
  intro i _; split_ifs <;> cases h : x i <;> simp [zSign,h]

theorem transverse_sign_gauge {n : ℕ} (t : Fin n→ℚ) :
    let U := transverseGauge t
    Uᴴ*U=1 ∧ U*Uᴴ=1 ∧ (∀ z : Config n→ℂ,Uᴴ*diagonal z*U=diagonal z) ∧
    ∀ i, Uᴴ*((t i:ℝ) • pauliX i)*U= -((|t i|:ℚ):ℝ) • pauliX i := by
  have self : (transverseGauge t)ᴴ=transverseGauge t := by
    simp only [transverseGauge,diagonal_conjTranspose]; congr 1; funext x; exact phase_star t x
  have sq : transverseGauge t*transverseGauge t=1 := by
    rw [transverseGauge,diagonal_mul_diagonal]; ext x y
    by_cases e : x=y <;> simp [diagonal_apply,one_apply,e,phase_square]
  dsimp only; rw [self]; refine ⟨sq,sq,?_,?_⟩
  · intro z; ext x y; simp only [transverseGauge,diagonal_mul,mul_diagonal,diagonal_apply]
    by_cases e : x=y <;> simp [e]
    linear_combination z y * phase_square t y
  · intro i
    have splitP (x : Config n) : signPhase t x=(∏ j∈Finset.univ.erase i, if 0<t j then zSign j x else 1)*
        (if 0<t i then zSign i x else 1) := (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    have flip (x : Config n) : signPhase t (flipBit i x)=(if 0<t i then -signPhase t x else signPhase t x) := by
      rw [splitP (flipBit i x),splitP x]
      have same : (∏ j∈Finset.univ.erase i,if 0<t j then zSign j (flipBit i x) else 1)=
          ∏ j∈Finset.univ.erase i,if 0<t j then zSign j x else 1 := by
        apply Finset.prod_congr rfl; intro j hj; simp [zSign,flipBit,(Finset.mem_erase.mp hj).1]
      rw [same]; split_ifs <;> cases h : x i <;> simp [zSign,flipBit,h]
    ext x y
    have px : pauliX i x y=if flipBit i x=y then 1 else 0 := by
      simp [pauliX,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,flipPerm,eq_comm]
    simp only [transverseGauge,diagonal_mul,mul_diagonal,Matrix.smul_apply,px,Complex.real_smul]
    split_ifs with e
    · subst y; rw [flip]
      by_cases h : 0<t i
      · simp [h,abs_of_pos h,mul_right_comm,phase_square,mul_assoc,mul_left_comm]
      · simp [h,abs_of_nonpos (le_of_not_gt h),mul_right_comm,phase_square,mul_assoc,mul_left_comm]
    · simp
end HYM072
