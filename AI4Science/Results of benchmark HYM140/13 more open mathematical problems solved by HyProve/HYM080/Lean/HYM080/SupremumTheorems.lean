import HYM080.Main
import HYM080.Suprema

/-! The two conclusions in the supremum notation of Remark 4.1 and Theorem 1.1. -/

noncomputable section
open Filter Set
open scoped Topology
namespace HYM080

/-- Both uniform limits in Remark 4.1, written with real spatial suprema. -/
theorem remark41_suprema {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {γ : Transverse n → ℝ}
    (hf : Reaction f) (hγ : GraphData γ) {u : Field n} (hu : IsMildSolution f γ u) :
    Tendsto (fun t => sSup (levelSlopeValues u (Ioo 0 1) t)) atTop (𝓝 0) ∧
    Tendsto (fun t => sSup (transverseGradientValues u t)) atTop (𝓝 0) := by
  obtain ⟨_, hlev, hgrad⟩ := (remark41 n hn f γ hf hγ).2 u hu
  exact ⟨(hlev.suprema (Set.nonempty_Ioo.mpr zero_lt_one)).2, hgrad.suprema.2⟩

/-- Original problem with its traveling-front assumption and the whole lower
range of levels, including levels arbitrarily close to zero. -/
theorem original_suprema {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {γ : Transverse n → ℝ}
    (hf : Reaction f) (hγ : GraphData γ) (hfront : PositiveSpeedFront f)
    {u : Field n} (hu : IsMildSolution f γ u) :
    (∀ l₀ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun t => sSup (levelSlopeValues u (Ioc 0 l₀) t)) atTop (𝓝 0)) ∧
    Tendsto (fun t => sSup (transverseGradientValues u t)) atTop (𝓝 0) := by
  obtain ⟨_, hlev, hgrad⟩ := (original n hn f γ hf hγ hfront).2 u hu
  exact ⟨fun l₀ hl₀ => ((hlev l₀ hl₀).suprema ⟨l₀,hl₀.1,le_rfl⟩).2, hgrad.suprema.2⟩

end HYM080
