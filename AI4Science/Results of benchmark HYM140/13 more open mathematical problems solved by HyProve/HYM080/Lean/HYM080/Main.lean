import HYM080.TemporalPDE
import HYM080.Evolution
import HYM080.GraphGeometry
import HYM080.VerticalSolution
import HYM080.Inverse
import HYM080.HeatSmoothing
import HYM080.WellPosed
import HYM080.Uniqueness

/-! The strengthened theorem of Remark 4.1 and the original traveling-front
problem, as a corollary. The constants used for convergence are uniform in
all transverse points and in every level of the open interval (0,1). -/

noncomputable section
open Filter Set
open scoped Topology NNReal
namespace HYM080

/-- All-level flattening for subgraph solutions with asymptotically
vanishing initial slope, for every C¹ reaction vanishing at 0 and 1. -/
theorem remark41 : Remark41Statement := by
  intro n _ f γ hf hγ
  refine ⟨⟨mild_exists hγ.measurable hf, ?_⟩, ?_⟩
  · intro u v hu hv t ht p z
    exact mild_unique hf hu hv ht p z
  · intro u hu
    have huC := hu.classicalEvolution hf hγ
    have hstrict (t : ℝ) (ht : 0 < t) (p : Transverse n) : StrictAnti (u t p) :=
      hu.vertical_strictAnti hf hγ.measurable ht p
    have hreg : RegularLevels u := regularLevels_of_spatial_contDiff
      (fun t ht => (huC.spatial t ht).of_le (by decide))
      (fun t ht p z => hu.vertical_deriv_neg hf hγ.measurable ht p z
        (huC.vertical_deriv ht p z).differentiableAt)
      (fun t ht p => (hu.vertical_limits hf hγ.measurable ht p).1)
      (fun t ht p => (hu.vertical_limits hf hγ.measurable ht p).2)
    have hrad : RadialComparison u :=
      radialComparison_of_classical huC hf hu.range (fun t ht p => (hstrict t ht p).antitone)
    have hlevels : LevelDecay u (Ioo 0 1) := by
      apply levelDecay_of_radialComparison hrad hstrict (fun t ht p l hl => (hreg.1 t ht p l hl).exists)
      obtain ⟨h, _, hrep, hincr⟩ := hγ.exists_coarseRepresentative
      intro L hL
      obtain ⟨C, hC, hcoarse⟩ := hincr L hL
      exact ⟨C, hC, fun t ht p q z =>
        hu.coarse_translate hf hγ.measurable L C (translated_graph_order hrep hcoarse) ht p q z⟩
    refine ⟨hreg, hlevels, ?_⟩
    apply transverseDecay_of_full_levelDecay hreg
      (fun t ht p z => hu.vertical_openRange hf hγ.measurable ht p z) _ hlevels
    obtain ⟨K, hK⟩ := uniform_vertical_lipschitz_of_restart hf hu
      (fun hs hst p z => hu.restart hf hγ.measurable hs hst p z)
    exact ⟨K, (eventually_ge_atTop (1 : ℝ)).mono (fun t ht => hK t ht)⟩

/-- The two limits in the benchmark problem, including levels approaching
zero. The original positive-speed traveling-front assumption is permitted. -/
theorem original : OriginalStatement := original_of_remark41 remark41

end HYM080
