module

public import HYM034.Foundation.Proofs.SymplecticGerms

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def linearForm2 (l m : ℝ) (z : Plane) : ℝ := l * z.1 + m * z.2

def linearForm2L (l m : ℝ) : Plane →L[ℝ] ℝ := l • fstL + m • sndL

@[simp] theorem linearForm2L_apply (l m : ℝ) (z : Plane) :
    linearForm2L l m z = linearForm2 l m z := rfl

def homogeneousShearField (l m a : ℝ) (n : ℕ) (z : Plane) : Plane :=
  (a * m * (linearForm2 l m z) ^ n, -a * l * (linearForm2 l m z) ^ n)

/-- Time-one map of the Hamiltonian `a/(n+1) * (l*x+m*y)^(n+1)`.
It is a globally defined polynomial map, with an explicit polynomial inverse. -/
def hamiltonianShear (l m a : ℝ) (n : ℕ) (z : Plane) : Plane :=
  z + homogeneousShearField l m a n z

def dHamiltonianShear (l m a : ℝ) (n : ℕ) (z : Plane) : Plane →L[ℝ] Plane :=
  (fstL + (a * m * (n : ℝ) * (linearForm2 l m z) ^ (n - 1)) • linearForm2L l m).prod
    (sndL - (a * l * (n : ℝ) * (linearForm2 l m z) ^ (n - 1)) • linearForm2L l m)

theorem linearForm2_hamiltonianShear (l m a : ℝ) (n : ℕ) (z : Plane) :
    linearForm2 l m (hamiltonianShear l m a n z) = linearForm2 l m z := by
  simp [linearForm2, hamiltonianShear, homogeneousShearField]
  ring

theorem hamiltonianShear_add (l m a b : ℝ) (n : ℕ) (z : Plane) :
    hamiltonianShear l m a n (hamiltonianShear l m b n z) =
      hamiltonianShear l m (a + b) n z := by
  change hamiltonianShear l m b n z +
    (a * m * linearForm2 l m (hamiltonianShear l m b n z) ^ n,
      -a * l * linearForm2 l m (hamiltonianShear l m b n z) ^ n) = _
  rw [linearForm2_hamiltonianShear]
  ext <;> simp [hamiltonianShear, homogeneousShearField] <;> ring

@[simp] theorem hamiltonianShear_zero_coefficient (l m : ℝ) (n : ℕ) (z : Plane) :
    hamiltonianShear l m 0 n z = z := by
  simp [hamiltonianShear, homogeneousShearField]

theorem hamiltonianShear_inverse (l m a : ℝ) (n : ℕ) :
    Function.LeftInverse (hamiltonianShear l m (-a) n) (hamiltonianShear l m a n) ∧
      Function.RightInverse (hamiltonianShear l m (-a) n) (hamiltonianShear l m a n) := by
  constructor <;> intro z <;> rw [hamiltonianShear_add] <;> simp

theorem analyticAt_hamiltonianShear (l m a : ℝ) (n : ℕ) (z : Plane) :
    AnalyticAt ℝ (hamiltonianShear l m a n) z := by
  unfold hamiltonianShear homogeneousShearField linearForm2
  fun_prop

theorem hasFDerivAt_hamiltonianShear (l m a : ℝ) (n : ℕ) (z : Plane) :
    HasFDerivAt (hamiltonianShear l m a n) (dHamiltonianShear l m a n z) z := by
  have hx : HasFDerivAt (fun z : Plane => z.1) fstL z := hasFDerivAt_fst
  have hy : HasFDerivAt (fun z : Plane => z.2) sndL z := hasFDerivAt_snd
  have hl : HasFDerivAt (linearForm2 l m) (linearForm2L l m) z :=
    (hx.const_mul l).add (hy.const_mul m)
  have hp := hl.pow n
  convert (hx.add (hp.const_mul (a * m))).prodMk
    (hy.sub (hp.const_mul (a * l))) using 1
  · funext v
    ext <;> simp [hamiltonianShear, homogeneousShearField]
    ring
  · apply ContinuousLinearMap.ext
    intro v
    ext <;> simp [dHamiltonianShear, smul_eq_mul] <;> ring

theorem hamiltonianShear_preserves_area (l m a : ℝ) (n : ℕ) (z : Plane) :
    PreservesFormAt areaForm (hamiltonianShear l m a n) z := by
  refine ⟨(hasFDerivAt_hamiltonianShear l m a n z).differentiableAt, ?_⟩
  rw [(hasFDerivAt_hamiltonianShear l m a n z).fderiv]
  intro v w
  simp [areaForm, dHamiltonianShear, linearForm2L, fstL, sndL]
  ring

theorem homogeneousShearField_isBigO (l m a : ℝ) (n : ℕ) :
    homogeneousShearField l m a n =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n) := by
  have hl : linearForm2 l m =O[𝓝 (0 : Plane)] (fun z => ‖z‖) := by
    convert ((linearForm2L l m).isBigO_id (𝓝 0)).norm_right using 1
    funext z
    exact (linearForm2L_apply l m z).symm
  exact ((hl.pow n).const_mul_left (a * m)).prod_left
    ((hl.pow n).const_mul_left (-a * l))

theorem hamiltonianShear_error (l m a : ℝ) (n : ℕ) :
    (fun z => hamiltonianShear l m a n z - z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n) := by
  simpa only [hamiltonianShear, add_sub_cancel_left] using
    homogeneousShearField_isBigO l m a n

@[simp] theorem hamiltonianShear_zero (l m a : ℝ) {n : ℕ} (hn : 0 < n) :
    hamiltonianShear l m a n 0 = 0 := by
  simp [hamiltonianShear, homogeneousShearField, linearForm2, zero_pow (Nat.ne_zero_of_lt hn)]

theorem hamiltonianShear_derivative_zero (l m a : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    HasFDerivAt (hamiltonianShear l m a n) (ContinuousLinearMap.id ℝ Plane) 0 := by
  have hd : dHamiltonianShear l m a n 0 = ContinuousLinearMap.id ℝ Plane := by
    have he : n - 1 ≠ 0 := by omega
    apply ContinuousLinearMap.ext
    intro v
    ext <;> simp [dHamiltonianShear, linearForm2, zero_pow he, fstL, sndL]
  simpa only [hd] using hasFDerivAt_hamiltonianShear l m a n 0

end HYM034.Foundation.Construction
