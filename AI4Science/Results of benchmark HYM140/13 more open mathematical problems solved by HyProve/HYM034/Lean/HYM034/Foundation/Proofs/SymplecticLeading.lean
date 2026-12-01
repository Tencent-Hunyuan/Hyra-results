module

public import HYM034.Foundation.Proofs.HomogeneousDifferential
public import HYM034.Foundation.Proofs.HamiltonianRealization

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def planeTrace (A : Plane →L[ℝ] Plane) : ℝ := (A (1, 0)).1 + (A (0, 1)).2

def planeDet (A : Plane →L[ℝ] Plane) : ℝ :=
  (A (1, 0)).1 * (A (0, 1)).2 - (A (1, 0)).2 * (A (0, 1)).1

theorem planeTrace_add (A B : Plane →L[ℝ] Plane) :
    planeTrace (A + B) = planeTrace A + planeTrace B := by
  simp [planeTrace]
  ring

theorem planeTrace_sub (A B : Plane →L[ℝ] Plane) :
    planeTrace (A - B) = planeTrace A - planeTrace B := by
  simp [planeTrace]
  ring

theorem planeTrace_smul (t : ℝ) (A : Plane →L[ℝ] Plane) :
    planeTrace (t • A) = t * planeTrace A := by
  simp [planeTrace, smul_eq_mul]
  ring

theorem planeDet_id_add (A : Plane →L[ℝ] Plane) :
    planeDet (ContinuousLinearMap.id ℝ Plane + A) = 1 + planeTrace A + planeDet A := by
  simp [planeTrace, planeDet]
  ring

theorem planeTrace_isBigO {A : Plane → Plane →L[ℝ] Plane} {n : ℕ}
    (hA : A =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n)) :
    (fun z => planeTrace (A z)) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n) := by
  have h₁ := ((ContinuousLinearMap.apply ℝ Plane (1, 0)).isBigO_comp A (𝓝 0)).trans hA
  have h₂ := ((ContinuousLinearMap.apply ℝ Plane (0, 1)).isBigO_comp A (𝓝 0)).trans hA
  exact ((isBigO_fst_prod' (f' := fun z => A z (1, 0))).trans h₁).add
    ((isBigO_snd_prod' (f' := fun z => A z (0, 1))).trans h₂)

theorem planeDet_isBigO {A : Plane → Plane →L[ℝ] Plane} {n : ℕ}
    (hA : A =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n)) :
    (fun z => planeDet (A z)) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + n)) := by
  have h₁ := ((ContinuousLinearMap.apply ℝ Plane (1, 0)).isBigO_comp A (𝓝 0)).trans hA
  have h₂ := ((ContinuousLinearMap.apply ℝ Plane (0, 1)).isBigO_comp A (𝓝 0)).trans hA
  have ha := (isBigO_fst_prod' (f' := fun z => A z (1, 0))).trans h₁
  have hb := (isBigO_snd_prod' (f' := fun z => A z (1, 0))).trans h₁
  have hc := (isBigO_fst_prod' (f' := fun z => A z (0, 1))).trans h₂
  have hd := (isBigO_snd_prod' (f' := fun z => A z (0, 1))).trans h₂
  simpa only [planeDet, pow_add] using (ha.mul hd).sub (hb.mul hc)

/-- For an analytic area-preserving germ `f = id + h + O(n+3)` with
`h = O(n+2)`, the divergence of `h` has strictly higher order than its
expected leading degree. The estimate uses actual derivatives and the exact
Jacobian identity on a neighborhood. -/
theorem symplectic_leading_divergence_order {f h : Plane → Plane} {n : ℕ}
    (hf : AnalyticAt ℝ f 0) (hh : AnalyticAt ℝ h 0)
    (hω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm f z)
    (hhO : h =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2)))
    (he : (fun z => f z - z - h z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) :
    (fun z => planeTrace (fderiv ℝ h z))
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2)) := by
  let u : Plane → Plane := fun z => f z - z
  let r : Plane → Plane := fun z => u z - h z
  have hu : AnalyticAt ℝ u 0 := hf.sub analyticAt_id
  have hr : AnalyticAt ℝ r 0 := hu.sub hh
  have huO : u =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2)) := by
    convert (he.trans (norm_pow_isBigO_of_le (by omega : n + 2 ≤ n + 3))).add hhO using 1
    funext z
    dsimp [u]
    abel
  have hdu := analytic_fderiv_order (n := n + 1) hu (by simpa only [Nat.add_assoc] using huO)
  have hdr := analytic_fderiv_order (n := n + 2) hr (by simpa only [Nat.add_assoc, r, u] using he)
  have hdet := (planeDet_isBigO hdu).trans
    (norm_pow_isBigO_of_le (by omega : n + 2 ≤ (n + 1) + (n + 1)))
  have hsum := hdet.neg_left.sub (planeTrace_isBigO hdr)
  apply hsum.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [hω, hf.eventually_analyticAt, hh.eventually_analyticAt] with z hωz hfz hhz
  have hduz : fderiv ℝ u z = fderiv ℝ f z - ContinuousLinearMap.id ℝ Plane :=
    (hfz.differentiableAt.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
  have hdrz : fderiv ℝ r z = fderiv ℝ u z - fderiv ℝ h z :=
    ((hfz.differentiableAt.sub differentiableAt_id).hasFDerivAt.sub
      hhz.differentiableAt.hasFDerivAt).fderiv
  have hw : planeDet (fderiv ℝ f z) = 1 := by
    simpa only [areaForm, planeDet, mul_zero, zero_mul, one_mul, mul_one, sub_zero] using
      hωz.2 (1, 0) (0, 1)
  have hid : fderiv ℝ f z = ContinuousLinearMap.id ℝ Plane + fderiv ℝ u z := by
    rw [hduz]
    abel
  rw [hid, planeDet_id_add] at hw
  rw [hdrz, planeTrace_sub]
  linarith

/-- The first nonlinear homogeneous term of an analytic area-preserving map
tangent to the identity is divergence-free. -/
theorem symplectic_leading_divergence_zero {f h : Plane → Plane} {n : ℕ}
    (hf : AnalyticAt ℝ f 0) (hh : ∀ z, AnalyticAt ℝ h z)
    (hω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm f z)
    (hhO : h =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2)))
    (hhom : ∀ (t : ℝ) z, h (t • z) = t ^ (n + 2) • h z)
    (he : (fun z => f z - z - h z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) :
    ∀ z, planeTrace (fderiv ℝ h z) = 0 := by
  have h0 : h 0 = 0 := by simpa using hhom 0 (0 : Plane)
  have hd0 : HasFDerivAt h (0 : Plane →L[ℝ] Plane) 0 := by
    apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
    simpa only [zero_add, h0, sub_zero, zero_apply] using
      hhO.trans_isLittleO (isLittleO_norm_pow_id (by omega : 1 < n + 2))
  apply homogeneous_eq_zero_of_higher_order (n := n + 1) _
    (symplectic_leading_divergence_order hf (hh 0) hω hhO he)
  intro t z
  by_cases ht : t = 0
  · subst t
    simp [hd0.fderiv, planeTrace]
  · rw [homogeneous_fderiv_smul (fun z => (hh z).differentiableAt)
      (n := n + 1) (by simpa only [Nat.add_assoc] using hhom) ht z, planeTrace_smul]
    rfl

/-- The homogeneous Hamiltonian obtained by contracting a divergence-free
vector field with the radial vector. -/
def radialHamiltonian (n : ℕ) (h : Plane → Plane) (z : Plane) : ℝ :=
  (z.2 * (h z).1 - z.1 * (h z).2) / ((n : ℝ) + 1)

/-- The radial Hamiltonian has exactly the prescribed vector field, using
Euler's identity and vanishing divergence. -/
theorem radialHamiltonian_field {h : Plane → Plane} {n : ℕ}
    (hd : Differentiable ℝ h)
    (hhom : ∀ (t : ℝ) z, h (t • z) = t ^ n • h z)
    (hdiv : ∀ z, planeTrace (fderiv ℝ h z) = 0) :
    hamiltonianField (radialHamiltonian n h) = h := by
  funext z
  have hx : HasFDerivAt (fun z : Plane => z.1) fstL z := hasFDerivAt_fst
  have hy : HasFDerivAt (fun z : Plane => z.2) sndL z := hasFDerivAt_snd
  have h₁ := (hd z).hasFDerivAt.fst
  have h₂ := (hd z).hasFDerivAt.snd
  have hH := ((hy.mul h₁).sub (hx.mul h₂)).mul_const (((n : ℝ) + 1)⁻¹)
  have heuler := homogeneous_euler_identity (hd z) hhom
  have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
  have hdz : fderiv ℝ h z z =
      z.1 • fderiv ℝ h z (1, 0) + z.2 • fderiv ℝ h z (0, 1) := by
    calc
      fderiv ℝ h z z = fderiv ℝ h z (z.1 • (1, 0) + z.2 • (0, 1)) := congrArg _ hz
      _ = _ := by rw [map_add, map_smul, map_smul]
  rw [hdz] at heuler
  have he₁ := congrArg Prod.fst heuler
  have he₂ := congrArg Prod.snd heuler
  have hdv := hdiv z
  change z.1 * (fderiv ℝ h z (1, 0)).1 + z.2 * (fderiv ℝ h z (0, 1)).1 =
    (n : ℝ) * (h z).1 at he₁
  change z.1 * (fderiv ℝ h z (1, 0)).2 + z.2 * (fderiv ℝ h z (0, 1)).2 =
    (n : ℝ) * (h z).2 at he₂
  dsimp [planeTrace] at hdv
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have heq : radialHamiltonian n h =
      fun z => (z.2 * (h z).1 - z.1 * (h z).2) * ((n : ℝ) + 1)⁻¹ := by
    funext z
    simp only [radialHamiltonian, div_eq_mul_inv]
  rw [heq]
  unfold hamiltonianField
  simp only [Pi.mul_apply, Pi.sub_apply] at hH
  rw [hH.fderiv]
  apply Prod.ext
  · simp [fstL, sndL, smul_eq_mul]
    field_simp
    linear_combination he₁ - z.1 * hdv
  · simp [fstL, sndL, smul_eq_mul]
    field_simp
    linear_combination he₂ - z.2 * hdv

theorem radialHamiltonian_homogeneous {h : Plane → Plane} {n : ℕ}
    (hhom : ∀ (t : ℝ) z, h (t • z) = t ^ n • h z) (t : ℝ) (z : Plane) :
    radialHamiltonian n h (t • z) = t ^ (n + 1) * radialHamiltonian n h z := by
  simp only [radialHamiltonian, hhom, pow_succ]
  change (t * z.2 * (t ^ n * (h z).1) - t * z.1 * (t ^ n * (h z).2)) / _ = _
  ring

end HYM034.Foundation.Construction
