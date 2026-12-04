import Formal.WireEnergy
import Formal.WireLength
import Formal.Affine
namespace HYM072
open Encoding
def WeightedPromise (pB pG : ℕ → ℝ) (N : ℕ) (z : WeightedWire) : Prop :=
  let (n,as,zs,a,b) := z
  0 < pG N ∧ 1/pG N ≤ (b.value-a.value : ℚ) ∧
    (∀ q u, (q,u) ∈ as → u<n ∧ 0 ≤ q.value ∧ (q.value:ℝ) ≤ pB N) ∧
    ∀ q u v, (q,(u,v)) ∈ zs → u<n ∧ v<n ∧ u≠v ∧ 0 ≤ q.value ∧ (q.value:ℝ) ≤ pB N
noncomputable def sourceWindow (z : WeightedWire) : EnergyWindow :=
  ⟨weightedEnergy z,z.2.2.2.1.value,z.2.2.2.2.value⟩
noncomputable def resultWindow (z : OccWire) : EnergyWindow :=
  ⟨occurrenceEnergy z,z.2.2.2.1.value,z.2.2.2.2.value⟩
end HYM072
