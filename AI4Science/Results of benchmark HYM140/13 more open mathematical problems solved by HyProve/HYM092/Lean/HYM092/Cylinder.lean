module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

/-! The differential operator on the logarithmic cylinder of Lemma 3.1.
The finite seed and its exact residual are evaluated before the fixed-point
correction. The five entries of a jet represent z, zτ, zττ, zθ and zθθ. -/

@[expose] public section
noncomputable section
namespace HYM092.Cylinder

structure Jet where
  val : ℝ
  dt : ℝ
  dtt : ℝ
  da : ℝ
  daa : ℝ

def Jet.add (h k : Jet) : Jet :=
  ⟨h.val + k.val, h.dt + k.dt, h.dtt + k.dtt, h.da + k.da, h.daa + k.daa⟩

def op (τ θ : ℝ) (z : Jet) : ℝ :=
  z.dtt + z.daa + 2 * (1 - 2 / τ) * z.dt + (1 - 4 / τ + 6 / τ^2) * z.val +
  (8 * Real.cos (2*θ) / τ) * (z.dt + (1 - 2 / τ) * z.val) +
  (4 * Real.sin (2*θ) / τ^2) * z.da

theorem op_add (τ θ : ℝ) (p q : Jet) :
    op τ θ (p.add q) = op τ θ p + op τ θ q := by
  simp only [op, Jet.add]
  ring

def mode (n q q₁ q₂ θ : ℝ) : Jet :=
  ⟨q * Real.cos (n*θ), q₁ * Real.cos (n*θ), q₂ * Real.cos (n*θ),
    -n * q * Real.sin (n*θ), -(n^2) * q * Real.cos (n*θ)⟩

/-- Multiplication by the drift couples a cosine mode only to its two
neighbours of index difference two. This identity also covers n = 1. -/
theorem op_mode (τ θ n q q₁ q₂ : ℝ) :
    op τ θ (mode n q q₁ q₂ θ) =
      (q₂ + 2*q₁ + (1-n^2)*q - 4*(q₁+q)/τ + 6*q/τ^2) * Real.cos (n*θ) +
      (4*(q₁+q)/τ - (8+2*n)*q/τ^2) * Real.cos ((n-2)*θ) +
      (4*(q₁+q)/τ + (2*n-8)*q/τ^2) * Real.cos ((n+2)*θ) := by
  rw [sub_mul n 2 θ, add_mul n 2 θ, Real.cos_sub, Real.cos_add]
  simp only [op, mode, div_eq_mul_inv]
  ring

def amplitude (a b c τ : ℝ) := a + b*τ⁻¹ + c*τ⁻¹^2
def amplitude₁ (b c τ : ℝ) := -b*τ⁻¹^2 - 2*c*τ⁻¹^3
def amplitude₂ (b c τ : ℝ) := 2*b*τ⁻¹^3 + 6*c*τ⁻¹^4

def rationalMode (n a b c τ θ : ℝ) : Jet :=
  mode n (amplitude a b c τ) (amplitude₁ b c τ) (amplitude₂ b c τ) θ

def seed (τ θ : ℝ) : Jet :=
  ((rationalMode 1 1 (-1) 0 τ θ).add (rationalMode 3 0 (1/2) (-13/8) τ θ)).add
    (rationalMode 5 0 0 (1/12) τ θ)

/-- The coefficients of orders 1, τ⁻¹ and τ⁻² vanish identically. -/
theorem op_seed (τ θ : ℝ) :
    op τ θ (seed τ θ) =
      τ⁻¹^3 * ((-27/2 + 143/4 * τ⁻¹) * Real.cos θ +
               (88/3 - 104/3 * τ⁻¹) * Real.cos (3*θ) +
               (-61/6 + 215/12 * τ⁻¹) * Real.cos (5*θ) +
               (1/3 - 1/2 * τ⁻¹) * Real.cos (7*θ)) := by
  simp only [seed, op_add, rationalMode, op_mode, amplitude, amplitude₁, amplitude₂]
  norm_num only [show (1 : ℝ) - 2 = -1 by norm_num,
    show (1 : ℝ) + 2 = 3 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num,
    show (3 : ℝ) + 2 = 5 by norm_num, show (5 : ℝ) - 2 = 3 by norm_num,
    show (5 : ℝ) + 2 = 7 by norm_num, neg_one_mul, one_mul, Real.cos_neg]
  simp only [div_eq_mul_inv, inv_pow]
  ring

/-- The jet indeed consists of the indicated first and second derivatives. -/
def Valid (F : ℝ → ℝ → Jet) : Prop :=
  ∀ τ θ, 0 < τ →
    HasDerivAt (fun t => (F t θ).val) (F τ θ).dt τ ∧
    HasDerivAt (fun t => (F t θ).dt) (F τ θ).dtt τ ∧
    HasDerivAt (fun x => (F τ x).val) (F τ θ).da θ ∧
    HasDerivAt (fun x => (F τ x).da) (F τ θ).daa θ

theorem valid_add {F G : ℝ → ℝ → Jet} (hf : Valid F) (hg : Valid G) :
    Valid (fun t x => (F t x).add (G t x)) := by
  intro t x ht
  obtain ⟨a,b,c,d⟩ := hf t x ht
  obtain ⟨a',b',c',d'⟩ := hg t x ht
  exact ⟨a.add a', b.add b', c.add c', d.add d'⟩

theorem amplitude_deriv (a b c τ : ℝ) (ht : τ ≠ 0) :
    HasDerivAt (amplitude a b c) (amplitude₁ b c τ) τ := by
  have h := hasDerivAt_inv ht
  convert ((hasDerivAt_const τ a).add (h.const_mul b)).add ((h.pow 2).const_mul c) using 1
  · rfl
  · simp only [amplitude₁, inv_pow]; ring

theorem amplitude₁_deriv (b c τ : ℝ) (ht : τ ≠ 0) :
    HasDerivAt (amplitude₁ b c) (amplitude₂ b c τ) τ := by
  have h := hasDerivAt_inv ht
  convert ((h.pow 2).const_mul (-b)).sub ((h.pow 3).const_mul (2*c)) using 1
  · rfl
  · simp only [amplitude₂, inv_pow]; ring

theorem valid_rationalMode (n a b c : ℝ) : Valid (rationalMode n a b c) := by
  intro t x ht
  have hn := (hasDerivAt_id x).const_mul n
  have hc := (Real.hasDerivAt_cos (n*x)).comp x hn
  have hs := (Real.hasDerivAt_sin (n*x)).comp x hn
  refine ⟨(amplitude_deriv a b c t ht.ne').mul_const _, (amplitude₁_deriv b c t ht.ne').mul_const _, ?_, ?_⟩
  · convert hc.const_mul (amplitude a b c t) using 1
    · rfl
    · simp only [rationalMode, mode]; ring
  · convert hs.const_mul (-n * amplitude a b c t) using 1
    · rfl
    · simp only [rationalMode, mode]; ring

theorem valid_seed : Valid seed :=
  valid_add (valid_add (valid_rationalMode 1 1 (-1) 0) (valid_rationalMode 3 0 (1/2) (-13/8)))
    (valid_rationalMode 5 0 0 (1/12))

end HYM092.Cylinder
