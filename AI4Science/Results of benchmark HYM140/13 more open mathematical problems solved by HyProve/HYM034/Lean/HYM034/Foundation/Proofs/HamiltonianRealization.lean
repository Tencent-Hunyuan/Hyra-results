module

public import HYM034.Foundation.Proofs.HomogeneousPowers

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- The Hamiltonian vector field computed from the actual real derivative. -/
def hamiltonianField (H : Plane → ℝ) (z : Plane) : Plane :=
  (fderiv ℝ H z (0, 1), -fderiv ℝ H z (1, 0))

def binaryHamiltonian (n : ℕ) (a : Fin (n + 2) → ℝ) (z : Plane) : ℝ :=
  ∑ j : Fin (n + 2), a j * z.1 ^ (j : ℕ) * z.2 ^ (n + 1 - j)

def powerHamiltonian (n : ℕ) (b : Fin (n + 2) → ℝ) (z : Plane) : ℝ :=
  ∑ i : Fin (n + 2), b i * (linearForm2 (i : ℝ) 1 z) ^ (n + 1)

def powerShearTerms (n : ℕ) (b : Fin (n + 2) → ℝ) : List ShearTerm :=
  List.ofFn (fun i : Fin (n + 2) => ⟨(i : ℝ), 1, (n + 1 : ℕ) * b i⟩)

theorem shearProductField_eq_sum (n : ℕ) (ts : List ShearTerm) (z : Plane) :
    shearProductField n ts z =
      (ts.map (fun t => homogeneousShearField t.l t.m t.a n z)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [shearProductField, List.map_cons, List.sum_cons, ih]

theorem powerHamiltonian_field (n : ℕ) (b : Fin (n + 2) → ℝ) :
    hamiltonianField (powerHamiltonian n b) = shearProductField n (powerShearTerms n b) := by
  funext z
  let D : Fin (n + 2) → Plane →L[ℝ] ℝ := fun i =>
    ((n + 1 : ℕ) * b i * (linearForm2 (i : ℝ) 1 z) ^ n) • linearForm2L (i : ℝ) 1
  have hd (i : Fin (n + 2)) :
      HasFDerivAt (fun x => b i * (linearForm2 (i : ℝ) 1 x) ^ (n + 1)) (D i) z := by
    have h := (((linearForm2L (i : ℝ) 1).hasFDerivAt (x := z)).pow (n + 1)).const_mul (b i)
    convert h using 1
    · funext x
      simp only [linearForm2L_apply]
    · apply ContinuousLinearMap.ext
      intro v
      simp [D, smul_eq_mul]
      ring
  have hsum : HasFDerivAt (powerHamiltonian n b) (∑ i, D i) z := by
    convert (HasFDerivAt.sum (u := Finset.univ) (fun i _ => hd i)) using 1
    funext x
    simp [powerHamiltonian]
  rw [hamiltonianField, hsum.fderiv, shearProductField_eq_sum]
  simp only [powerShearTerms, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  apply Prod.ext
  · simp [D, homogeneousShearField, linearForm2, Prod.fst_sum]
  · simp [D, homogeneousShearField, linearForm2, Prod.snd_sum]
    congr 1
    funext i
    ring

/-- A canonical realization of the Hamiltonian vector field of every real
homogeneous binary polynomial of degree at least three. This is a construction
of actual maps with actual derivatives; it is not a formal-series assertion. -/
theorem homogeneous_hamiltonian_canonical_realization {n : ℕ} (hn : 2 ≤ n)
    (a : Fin (n + 2) → ℝ) :
    ∃ f g : Plane → Plane,
      (∀ z, AnalyticAt ℝ f z) ∧ (∀ z, AnalyticAt ℝ g z) ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f ∧ f 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm f z) ∧
      (fun z => f z - z - hamiltonianField (binaryHamiltonian n a) z)
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 1)) := by
  obtain ⟨b, hb⟩ := homogeneous_binary_power_basis (n + 1) a
  have hH : binaryHamiltonian n a = powerHamiltonian n b := by
    funext z
    simpa only [binaryHamiltonian, powerHamiltonian, linearForm2, one_mul] using hb z.1 z.2
  let ts := powerShearTerms n b
  refine ⟨shearProduct n ts, shearProductInv n ts, analyticAt_shearProduct n ts,
    analyticAt_shearProductInv n ts, (shearProduct_inverse n ts).1,
    (shearProduct_inverse n ts).2, shearProduct_zero (by omega) ts,
    shearProduct_preserves_area n ts, ?_⟩
  rw [hH, powerHamiltonian_field]
  exact shearProduct_jet hn ts

end HYM034.Foundation.Construction
