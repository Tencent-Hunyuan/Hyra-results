import HYM080.GaussianDensity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace HYM080

/-- A bound for the centered Gaussian exponent on bounded sets of centers. -/
private theorem squaredDistance_bound {n : ℕ} (x y : Transverse n × ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) :
    ‖y.1‖^2 + y.2^2 ≤ 2 * (‖y.1-x.1‖^2 + (y.2-x.2)^2) + 4*R^2 := by
  have hx1 : ‖x.1‖ ≤ R := (norm_fst_le x).trans hx
  have hx2 : |x.2| ≤ R := (norm_snd_le x).trans hx
  have hx1' := (sq_le_sq₀ (norm_nonneg x.1) hR).mpr hx1
  have hx2' := (sq_le_sq₀ (abs_nonneg x.2) hR).mpr hx2
  rw [sq_abs] at hx2'
  have htri : ‖y.1‖ ≤ ‖y.1 - x.1‖ + ‖x.1‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y.1-x.1) x.1
  have htri' := (sq_le_sq₀ (norm_nonneg y.1) (by positivity)).mpr htri
  nlinarith [sq_nonneg (‖y.1-x.1‖-‖x.1‖), sq_nonneg (y.2 - 2*x.2)]

private theorem gaussian_exponent_bound {Y D R2 τ s T : ℝ}
    (hY : 0≤Y) (hR2 : 0≤R2) (hτ : 0<τ) (hτs : τ≤s) (hsT : s≤T)
    (hYDR : Y ≤ 2*D+2*R2) :
    -D/(4*s) ≤ R2/(4*τ) + (-Y/(8*T)) := by
  have hs : 0<s := hτ.trans_le hτs
  calc
    -D/(4*s) ≤ (R2 - Y/2)/(4*s) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = R2/(4*s) - Y/(8*s) := by ring
    _ ≤ R2/(4*τ) - Y/(8*T) := by
      apply sub_le_sub
      · exact div_le_div_of_nonneg_left hR2 (by positivity) (by linarith)
      · exact div_le_div_of_nonneg_left hY (by positivity) (by linarith)
    _ = _ := by ring

private theorem polynomial_exp_domination {Y T : ℝ} (hY : 0 ≤ Y) (hT : 0 < T) (k : ℕ) :
    (1+Y)^k * Real.exp (-Y / (8*T)) ≤
      ((16*T)^k * (k.factorial : ℝ) * Real.exp (1/(16*T))) * Real.exp (-Y/(16*T)) := by
  let U := (1+Y)/(16*T)
  have hU : 0≤U := by dsimp [U]; positivity
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfac := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp U hU k)
  have hsplit : 1+Y = 16*T*U := by dsimp [U]; field_simp
  have hsum : U + -Y/(8*T) = 1/(16*T) + -Y/(16*T) := by dsimp [U]; ring
  calc
    (1+Y)^k * Real.exp (-Y/(8*T)) = (16*T)^k * U^k * Real.exp (-Y/(8*T)) := by
      rw [hsplit, mul_pow]
    _ ≤ (16*T)^k * (Real.exp U * (k.factorial : ℝ)) * Real.exp (-Y/(8*T)) := by
      gcongr
    _ = (16*T)^k * (k.factorial : ℝ) * (Real.exp U * Real.exp (-Y/(8*T))) := by ring
    _ = _ := by rw [← Real.exp_add, hsum, Real.exp_add]; ring

/-- A single volume-integrable envelope for all kernels on a positive-time
strip with bounded centers, including any fixed polynomial weight in y. -/
theorem exists_heatDensity_dominator (n k : ℕ) {τ T R : ℝ}
    (hτ : 0 < τ) (hτT : τ ≤ T) (hR : 0 ≤ R) :
    ∃ b : Transverse n × ℝ → ℝ, Integrable b volume ∧
      ∀ s ∈ Icc τ T, ∀ x : Transverse n × ℝ, ‖x‖ ≤ R → ∀ y : Transverse n × ℝ,
        heatDensity s x.1 x.2 y * (1 + ‖y.1‖^2 + y.2^2)^k ≤ b y := by
  let P := fun r : ℝ => (Real.sqrt (4 * Real.pi * r))⁻¹ ^ (n+1)
  let C := P τ * Real.exp (2*R^2/(4*τ)) * ((16*T)^k * (k.factorial : ℝ) * Real.exp (1/(16*T)))
  have hT : 0 < T := hτ.trans_le hτT
  have hT4 : 0 < 4*T := by positivity
  have hP4 : P (4*T) ≠ 0 := by dsimp [P]; positivity
  refine ⟨fun y => (C/P (4*T)) * heatDensity (4*T) (0 : Transverse n) 0 y,
    (integrable_heatDensity hT4 (0 : Transverse n) 0).const_mul _, ?_⟩
  intro s hs x hx y
  let D := ‖y.1-x.1‖^2+(y.2-x.2)^2
  let Y := ‖y.1‖^2+y.2^2
  have hs' : 0<s := hτ.trans_le hs.1
  have hY : 0≤Y := by dsimp [Y]; positivity
  have hb : Y ≤ 2*D+2*(2*R^2) := by
    dsimp [Y,D]
    linarith [squaredDistance_bound x y hR hx]
  have hë := gaussian_exponent_bound hY (by positivity : 0≤2*R^2) hτ hs.1 hs.2 hb
  have hP : P s ≤ P τ := by
    dsimp [P]
    gcongr
    exact hs.1
  change heatDensity s x.1 x.2 y * (1 + ‖y.1‖^2 + y.2^2)^k ≤
    C/P (4*T) * heatDensity (4*T) (0 : Transverse n) 0 y
  rw [heatDensity_eq_radial hs', heatDensity_eq_radial hT4]
  simp only [sub_zero]
  change P s * Real.exp (-D/(4*s)) * (1 + ‖y.1‖^2 + y.2^2)^k ≤
    C/P (4*T) * (P (4*T) * Real.exp (-Y/(4*(4*T))))
  have hw : 1 + ‖y.1‖^2 + y.2^2 = 1+Y := by dsimp [Y]; ring
  rw [hw, show 4*(4*T)=16*T by ring]
  calc
    P s * Real.exp (-D/(4*s)) * (1+Y)^k ≤
        P τ * Real.exp (2*R^2/(4*τ) + -Y/(8*T)) * (1+Y)^k := by
      have hPs : 0 ≤ P τ := by dsimp [P]; positivity
      gcongr
    _ = (P τ * Real.exp (2*R^2/(4*τ))) * ((1+Y)^k * Real.exp (-Y/(8*T))) := by
      rw [Real.exp_add]; ring
    _ ≤ (P τ * Real.exp (2*R^2/(4*τ))) *
        (((16*T)^k * (k.factorial : ℝ) * Real.exp (1/(16*T))) * Real.exp (-Y/(16*T))) := by
      apply mul_le_mul_of_nonneg_left (polynomial_exp_domination hY hT k)
      dsimp [P]
      positivity
    _ = C/P (4*T) * (P (4*T) * Real.exp (-Y/(16*T))) := by
      dsimp only [C]
      field_simp

end HYM080
