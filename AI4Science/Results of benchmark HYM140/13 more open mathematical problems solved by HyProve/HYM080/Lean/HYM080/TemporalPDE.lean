import HYM080.TemporalEvolution
import HYM080.SourceTime
import HYM080.HeatGenerator
import HYM080.SpatialRegularity

/-! Positive-time classical regularity of the actual mild solution in the
problem, including identification of its time derivative. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HYM080

theorem IsMildSolution.classicalEvolution {n : ℕ} {f : ℝ → ℝ}
    {γ : Transverse n → ℝ} {u : Field n} (hu : IsMildSolution f γ u)
    (hf : Reaction f) (hγ : GraphData γ) : ClassicalEvolution f u := by
  obtain ⟨hspace, hbound, hD, hDD⟩ := hu.spatial_smoothing hf hγ.measurable
  exact hu.classical_of_spatial_estimates hf hγ.measurable
    (fun x hx => (hu.positive_continuousAt hf hγ.measurable hx.1 x.2.1 x.2.2).continuousWithinAt)
    hspace hD hDD (fun t ht x => heat_generator (hspace t ht) (hbound t ht) x)

end HYM080
