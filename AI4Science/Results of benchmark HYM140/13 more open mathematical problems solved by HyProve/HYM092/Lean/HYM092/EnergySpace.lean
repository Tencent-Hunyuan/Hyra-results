module

public import HYM092.Weak
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

/-! The torus energy space is the completion of the jets of smooth
periodic scalar functions in the Hilbert norm with three real L²
components. In particular its inclusion into the Hilbert product is
isometric and its coordinate maps have norm at most one. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace HYM092

abbrev CellL2 := Lp ℝ 2 cellVol
abbrev JetHilbert := PiLp 2 (fun _ : Fin 3 => CellL2)

theorem cont_memLp (f : Plane → ℝ) (hf : Continuous f) : MemLp f 2 cellVol :=
  (test_memLp_top hf).mono_exponent (by simp)

def contL2 (f : Plane → ℝ) (hf : Continuous f) : CellL2 :=
  (cont_memLp f hf).toLp f

theorem contL2_ae (f : Plane → ℝ) (hf : Continuous f) :
    (contL2 f hf : Plane → ℝ) =ᵐ[cellVol] f :=
  (cont_memLp f hf).coeFn_toLp

theorem cellL2_inner (f g : CellL2) :
    inner ℝ f g = ∫ x, f x * g x ∂cellVol := by
  rw [MeasureTheory.L2.inner_def]
  congr 1
  ext x
  exact mul_comm (g x) (f x)

theorem cellL2_inner_cont (f : CellL2) (g : Plane → ℝ) (hg : Continuous g) :
    inner ℝ f (contL2 g hg) = ∫ x, f x * g x ∂cellVol := by
  rw [cellL2_inner]
  apply integral_congr_ae
  filter_upwards [contL2_ae g hg] with x hx
  rw [hx]

theorem contL2_inner_cont (f g : Plane → ℝ) (hf : Continuous f) (hg : Continuous g) :
    inner ℝ (contL2 f hf) (contL2 g hg) = ∫ x, f x * g x ∂cellVol := by
  rw [cellL2_inner_cont]
  apply integral_congr_ae
  filter_upwards [contL2_ae f hf] with x hx
  rw [hx]

def rawTestJet (φ : SpaceTest) : JetHilbert :=
  WithLp.toLp 2 ![contL2 φ.val φ.smooth.continuous,
                   contL2 (dx φ.val) (smooth_dx φ.smooth).continuous,
                   contL2 (dy φ.val) (smooth_dy φ.smooth).continuous]

def energyCarrier : Submodule ℝ JetHilbert :=
  (Submodule.span ℝ (Set.range rawTestJet)).topologicalClosure

abbrev EnergySpace := ↥energyCarrier

instance energy_complete : CompleteSpace EnergySpace := by
  unfold EnergySpace energyCarrier
  infer_instance

def testJet (φ : SpaceTest) : EnergySpace :=
  ⟨rawTestJet φ, (Submodule.span ℝ (Set.range rawTestJet)).le_topologicalClosure
    (Submodule.subset_span ⟨φ,rfl⟩)⟩

def energyComponent (i : Fin 3) : EnergySpace →L[ℝ] CellL2 :=
  (PiLp.proj 2 (fun _ : Fin 3 => CellL2) i).comp energyCarrier.subtypeL

@[simp] theorem energyComponent_apply (i : Fin 3) (w : EnergySpace) :
    energyComponent i w = w.val i := rfl

@[simp] theorem component_testJet_zero (φ : SpaceTest) :
    energyComponent 0 (testJet φ) = contL2 φ.val φ.smooth.continuous := rfl

@[simp] theorem component_testJet_one (φ : SpaceTest) :
    energyComponent 1 (testJet φ) = contL2 (dx φ.val) (smooth_dx φ.smooth).continuous := rfl

@[simp] theorem component_testJet_two (φ : SpaceTest) :
    energyComponent 2 (testJet φ) = contL2 (dy φ.val) (smooth_dy φ.smooth).continuous := rfl

theorem norm_energyComponent_le (i : Fin 3) (w : EnergySpace) :
    ‖energyComponent i w‖ ≤ ‖w‖ := PiLp.norm_apply_le w.val i

theorem energy_inner (w z : EnergySpace) :
    inner ℝ w z = ∑ i : Fin 3, inner ℝ (energyComponent i w) (energyComponent i z) := rfl

/-- A continuous linear identity verified on all test jets holds on the
whole completed energy space. -/
theorem energy_annihilate (F : JetHilbert →L[ℝ] ℝ) (h : ∀ φ : SpaceTest, F (rawTestJet φ) = 0)
    (w : EnergySpace) : F w.val = 0 := by
  have hspan : Submodule.span ℝ (Set.range rawTestJet) ≤ F.ker :=
    Submodule.span_le.mpr (by rintro a ⟨φ,rfl⟩; exact h φ)
  exact (Submodule.topologicalClosure_minimal _ hspan F.isClosed_ker) w.property

end HYM092
