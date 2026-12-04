import Formal.OccurrenceTheorem
import Formal.Proof.OccurrenceReduction
import Formal.Proof.GraphExport
import Formal.Proof.Scale
import Mathlib.Tactic
namespace HYM072
variable {n m M : ℕ}

theorem occurrence_target_monotone (R : ℕ → ℚ) (mono : Monotone R) (hp : ∀ x, 0≤R x) :
    Monotone (occurrenceTarget R) := by
  intro a b h
  have hpa := hp a
  have hpb := hp b
  unfold occurrenceTarget scaleDominator
  gcongr <;> first | positivity | exact mono h | exact_mod_cast h

theorem occurrence_to_graph (N : ℕ) (a b : ℚ) (w : Fin m → Fin n) (u v : Fin M → Fin n)
    (R : ℕ → ℚ) (mono : Monotone R) (rpos : ∀ i, 1≤R i) (hN : 1≤N) (hm : m≤N) (hM : M≤N)
    (gap : 1/R N≤b-a) :
    let g := b-a
    let K := chainCount reductionScaleConstant N g
    let L := chainScale K
    let α := chainAlpha L
    let β := assemblyOffset K (portTolerance m M L g) w u v
    let η := α*g/16
    let z := occurrenceOutput N a b w u v
    let source := matrixGround (workTerms w+pairTerms u v)
    let output := wireGraphEnergy fixedInteraction z
    legalGraph z ∧ N≤z.1 ∧ 1/scaleDominator reductionScaleConstant N (R N)≤α ∧
      |output-((β:ℝ)+(α:ℝ)*source)|≤η ∧ z.2.2.1.value=β+α*a+η ∧ z.2.2.2.value=β+α*b-η ∧
      z.2.2.2.value-z.2.2.1.value=7*α*g/8 ∧ 1/occurrenceTarget R z.1≤z.2.2.2.value-z.2.2.1.value ∧
      (source≤a → output≤z.2.2.1.value) ∧ (b≤source → (z.2.2.2.value:ℝ)≤output) := by
  let g := b-a
  let K := chainCount reductionScaleConstant N g
  let L := chainScale K
  let ep := portTolerance m M L g
  let α := chainAlpha L
  let β := assemblyOffset K ep w u v
  let η := α*g/16
  let z := occurrenceOutput N a b w u v
  let G := assembleOccurrences K ep w u v
  let ps := (assemblyRequests K w u v).map (fieldUse (ep/(K+1)))
  let lab := outputNumbering (chainSiteLabels n M) (chainGraph u v) ps
  let E := (lab.2.sumCongr (Equiv.refl (Fin N))).trans finSumFinEquiv
  let D := disjointGraph G.network.graph (isolatedGraph N).graph
  have r : 0<R N := lt_of_lt_of_le zero_lt_one (rpos N)
  have hg : 0<g := (one_div_pos.mpr r).trans_le gap
  have inv : 1/g≤R N := (div_le_iff₀ hg).mpr (by simpa [mul_comm] using (div_le_iff₀ r).mp gap)
  obtain ⟨_,nL,_⟩ := precision_for_occurrences N g hN hg
  have lp : 0<L := (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN) : (0:ℚ)<N).trans_le nL
  have apos : 0<α := by dsimp [α,chainAlpha]; positivity
  let P := scaleDominator reductionScaleConstant N (R N)
  have scale : 16*L^3≤P := (chain_precision_bounds reductionScaleConstant N g (R N) hN hg inv).2.2
  have ppos : 0<P := lt_of_lt_of_le (by positivity) scale
  have abnd : 1/P≤α := one_div_le_one_div_of_le (by positivity) scale
  have hh : fixedInteraction.IsHermitian := palette_is_fixed ▸ palette_hermitian _ _ _
  have energy := scaled_assembly_error N g hN hg hm hM w u v
  have same : wireGraphEnergy fixedInteraction z = matrixGround (graphOp fixedInteraction G.network.graph) := by
    change wireGraphEnergy fixedInteraction (exportGraph E D (β+α*a+η) (β+α*b-η))=_
    apply (graph_export_energy E D _ _ _ hh).trans
    apply (graph_disjoint_additivity fixedInteraction hh G.network.graph (isolatedGraph N).graph).trans
    have empty := isolated_graph_ground N fixedInteraction
    change matrixGround (graphOp fixedInteraction (isolatedGraph N).graph)=0 at empty
    rw [empty,add_zero]
  have err : |wireGraphEnergy fixedInteraction z-((β:ℝ)+(α:ℝ)*matrixGround (workTerms w+pairTerms u v))|≤(η:ℝ) := by
    rw [same]; exact energy
  have size : N≤z.1 := by change N≤lab.1+N; omega
  have lo : z.2.2.1.value=β+α*a+η := fractionOf_value _
  have hi : z.2.2.2.value=β+α*b-η := fractionOf_value _
  have dg : z.2.2.2.value-z.2.2.1.value=7*α*g/8 := by rw [lo,hi]; dsimp [η,g]; ring
  have dpos : 0<7*α*g/8 := by positivity
  have legal : legalGraph z := (exported_legality E D _ _ (by
    change β+α*a+η<β+α*b-η
    rw [← dg,lo,hi] at dpos; linarith)).1
  have qN : 1/occurrenceTarget R N ≤ 7*α*g/8 := by
    have q := mul_le_mul abnd gap (by positivity : 0≤1/R N) apos.le
    change 1/((8/7)*P*R N)≤_
    calc
      _ = (7/8)*(1/P*(1/R N)) := by ring
      _ ≤ (7/8)*(α*g) := by gcongr
      _ = _ := by ring
  have qpos : 0<occurrenceTarget R N := by change 0<8/7*P*R N; positivity
  have q := (one_div_le_one_div_of_le qpos (occurrence_target_monotone R mono (fun i => (rpos i).trans' zero_le_one) size)).trans qN
  refine ⟨legal,size,abnd,err,lo,hi,dg,?_,?_,?_⟩
  · exact q.trans_eq dg.symm
  · intro h
    change wireGraphEnergy fixedInteraction z≤(z.2.2.1.value:ℝ)
    rw [lo]; push_cast
    have hα : 0≤(α:ℝ) := by exact_mod_cast apos.le
    linarith only [(abs_le.mp err).2,mul_le_mul_of_nonneg_left h hα]
  · intro h
    change (z.2.2.2.value:ℝ)≤wireGraphEnergy fixedInteraction z
    rw [hi]; push_cast
    have hα : 0≤(α:ℝ) := by exact_mod_cast apos.le
    linarith only [(abs_le.mp err).1,mul_le_mul_of_nonneg_left h hα]
end HYM072
