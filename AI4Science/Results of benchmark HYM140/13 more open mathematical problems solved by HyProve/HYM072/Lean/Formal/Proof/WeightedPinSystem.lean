import Formal.WeightedPinSystem
import Formal.Proof.Sectors
import Formal.Proof.Spectator
import Formal.Proof.TransversePin
import Formal.Proof.Pauli
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder

private theorem atSite_add {n : ℕ} (u : Fin n) (A B : Matrix Bool Bool ℂ) :
    atSite u (A+B) = atSite u A + atSite u B := by
  ext i j; simp only [Matrix.add_apply,atSite]; split_ifs <;> simp
private theorem atSite_smul {n : ℕ} (u : Fin n) (c : ℝ) (A : Matrix Bool Bool ℂ) :
    atSite u (c • A) = c • atSite u A := by
  ext i j; simp only [Matrix.smul_apply,atSite]; split_ifs <;> simp

theorem ancilla_site_paulis {m : ℕ} (i : Fin m) : atSite i ancillaA=localA i ∧ atSite i ancillaZ=pauliZ i := by
  have hz : atSite i ancillaZ=pauliZ i := by
    rw [ancillaZ,atSite_diagonal,pauliZ]
    congr 1; funext s; cases eq : s i <;> simp [spinSign,zSign,eq]
  let X : Matrix Bool Bool ℂ := fun a b => if a=b then 0 else 1
  have hx := atSite_x i X (fun b => by simp [X]) (fun b => by cases b <;> simp [X])
  have ha : ancillaA = (-1:ℝ) • X + (3/4:ℝ) • ancillaZ := by
    ext a b; simp only [Matrix.add_apply,Matrix.smul_apply]; cases a <;> cases b <;> norm_num [ancillaA,ancillaZ,X,spinSign,diagonal_apply,Complex.real_smul]
  refine ⟨?_,hz⟩
  rw [ha, atSite_add,atSite_smul,atSite_smul,hz,hx,localA]
  ext a b; simp [Complex.real_smul]

theorem correctingTerm_tensors {n m : ℕ} (u : Fin n) (i : Fin m) (W v : ℝ) :
    correctingTerm u i W v = W • ((1 : QMatrix n) ⊗ₖ (localA i+(5/4:ℝ) • 1)) +
      v • (pauliZ u ⊗ₖ (pauliZ i+(3/5:ℝ) • 1)) := by
  have hA := (ancilla_site_paulis i).1
  have hZ := (ancilla_site_paulis i).2
  ext ⟨x,a⟩ ⟨y,b⟩
  simp only [correctingTerm,sectors,cancelField,atSite_add,atSite_smul,hA,hZ,single_site_one,
    Matrix.add_apply,Matrix.smul_apply,kronecker_apply,one_apply,pauliZ,diagonal_apply]
  by_cases eq : x=y
  · subst y; simp [Complex.real_smul,zSign,spinSign]; cases h : x u <;> split_ifs <;> simp_all <;> ring
  · simp [eq]

theorem correctingTerm_lower {n m : ℕ} (u : Fin n) (i : Fin m) (W v ε : ℝ) (he : 0<ε)
    (hv : 0≤v) (hW : (4/5)^2*v^2/ε+(6/5)*v ≤ 2*(5/4)*W) :
    (correctingTerm u i W v + ε • 1).PosSemidef := by
  have eq : correctingTerm u i W v + ε • 1 = sectors (fun x => atSite i (cancelField (x u) W v+ε • 1)) := by
    ext ⟨x,a⟩ ⟨y,b⟩
    by_cases hx : x=y <;> by_cases ha : a=b <;>
      simp [correctingTerm,sectors,atSite_add,atSite_smul,single_site_one,one_apply,hx,ha]
  rw [eq]
  exact sector_positivity _ fun _ => atSite_positive i _ (transverse_pin_lower _ _ _ he hv hW _)

theorem transverse_global_decomposition {n m : ℕ} (D : QMatrix n) (u : Fin m → Fin n)
    (h : Fin m → ℝ) (W : ℝ) : transverseOutput D u h W + (5/4*W*m : ℝ) • 1 =
      transverseInput D u h ⊗ₖ (1 : QMatrix m) + ∑ i, correctingTerm (u i) i W (5/4*h i) := by
  have term (i : Fin m) :
      h i • (localA (u i) ⊗ₖ (1 : QMatrix m)) + W • ((1 : QMatrix n) ⊗ₖ localA i) +
        (5/4*h i : ℝ) • (pauliZ (u i) ⊗ₖ pauliZ i) + (5/4*W:ℝ) • 1 =
      -(h i • pauliX (u i)) ⊗ₖ (1 : QMatrix m) + correctingTerm (u i) i W (5/4*h i) := by
    rw [correctingTerm_tensors,localA]
    ext ⟨x,a⟩ ⟨y,b⟩
    simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,kronecker_apply,one_apply]
    by_cases hx : x=y <;> by_cases ha : a=b <;>
      simp [hx,ha,Prod.mk.injEq,Complex.real_smul] <;> ring
  have total := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => term i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at total
  simp only [← Nat.cast_smul_eq_nsmul ℝ,smul_smul] at total
  unfold transverseOutput transverseInput
  ext ⟨x,a⟩ ⟨y,b⟩
  have ht := congrArg (fun A : Matrix (Config n × Config m) (Config n × Config m) ℂ => A (x,a) (y,b)) total
  simp only [Matrix.add_apply,Matrix.sum_apply,kronecker_apply,Matrix.sub_apply,Matrix.neg_apply,
    Matrix.smul_apply,Matrix.one_apply,Finset.sum_mul,Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_mul, Complex.real_smul] at ht ⊢
  push_cast at ht ⊢
  simp only [← Finset.sum_mul] at ht ⊢
  linear_combination ht
end HYM072
