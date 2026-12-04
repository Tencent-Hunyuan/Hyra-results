import Formal.Affine
import Mathlib.Tactic
namespace HYM072

theorem affine_identity (x : EnergyWindow) : AffineEstimate.identity.Fits x x := by
  simp [AffineEstimate.identity, AffineEstimate.Fits]

theorem affine_compose (f g : AffineEstimate) (x y z : EnergyWindow)
    (hf : f.Fits x y) (hg : g.Fits y z) : (f.thenStep g).Fits x z := by
  obtain ⟨fs,fe,he,hlo,hhi⟩ := hf
  obtain ⟨gs,ge,he',hlo',hhi'⟩ := hg
  dsimp [AffineEstimate.thenStep, AffineEstimate.Fits]
  refine ⟨mul_pos gs fs, by positivity, ?_, ?_, ?_⟩
  · calc
      _ = |(z.energy - (g.offset+g.scale*y.energy)) +
            g.scale * (y.energy - (f.offset+f.scale*x.energy))| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add he' (by
        rw [abs_mul, abs_of_pos gs]
        exact mul_le_mul_of_nonneg_left he gs.le))
  · rw [hlo', hlo]; ring
  · rw [hhi', hhi]; ring

theorem affine_preserves_decision (f : AffineEstimate) (x y : EnergyWindow)
    (hf : f.Fits x y) : (x.energy ≤ x.lower → y.energy ≤ y.lower) ∧
    (x.upper ≤ x.energy → y.upper ≤ y.energy) := by
  obtain ⟨fs,_,he,hl,hu⟩ := hf
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  constructor <;> intro h
  · rw [hl]; linarith [mul_le_mul_of_nonneg_left h fs.le]
  · rw [hu]; linarith [mul_le_mul_of_nonneg_left h fs.le]

theorem affine_gap (f : AffineEstimate) (x y : EnergyWindow) (hf : f.Fits x y)
    (budget : f.error ≤ f.scale*(x.upper-x.lower)/8) :
    3/4*f.scale*(x.upper-x.lower) ≤ y.upper-y.lower := by
  obtain ⟨_,_,_,hl,hu⟩ := hf
  rw [hu, hl]
  linarith only [budget]

theorem affine_iterate (x : ℕ → EnergyWindow) (f : ℕ → AffineEstimate)
    (h : ∀ i, (f i).Fits (x i) (x (i+1))) (k : ℕ) :
    (Nat.rec (motive := fun _ => AffineEstimate) AffineEstimate.identity (fun i acc => acc.thenStep (f i)) k).Fits (x 0) (x k) := by
  induction k with
  | zero => exact affine_identity _
  | succ k ih => exact affine_compose _ _ _ _ _ ih (h k)

/-- Numerical promise for a single stage, using dominators at the output length. -/
theorem affine_inverse_gap (f : AffineEstimate) (x y : EnergyWindow) (hf : f.Fits x y)
    (budget : f.error ≤ f.scale*(x.upper-x.lower)/8)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hscale : 1/p ≤ f.scale) (hgap : 1/q ≤ x.upper-x.lower) :
    1 / (2*(1+p)*(1+q)) ≤ y.upper-y.lower := by
  apply le_trans _ (affine_gap f x y hf budget)
  have mult := mul_le_mul hscale hgap (by positivity : (0 : ℝ) ≤ 1/q) hf.1.le
  calc
    1 / (2*(1+p)*(1+q)) ≤ 3/4*((1/p)*(1/q)) := by
      field_simp
      nlinarith [mul_pos hp hq]
    _ ≤ _ := by nlinarith only [mult]

end HYM072
