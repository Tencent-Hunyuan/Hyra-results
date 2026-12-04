import Formal.PortConstruction
import Formal.Proof.PortLayout
import Formal.Proof.PortCalibration
import Formal.Proof.Scale
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Matrix.Norms.L2Operator

theorem port_labels_centre (L : PortLists) (S : ℕ) : portLabels L S (.inl 0) = .inl () := by
  simp [portLabels,finSumFinEquiv,Fin.addCases]
  split_ifs with eq
  · rfl
  · exfalso; apply eq; rfl

theorem assembled_port_counts (s : PortSettings) (k : ℕ) :
    let e := 2^(k+7)
    let L := portLists s e
    let S := portGraphScale L (1/(2:ℚ)^k)
    (assemblePort s k).fresh = 2+2*S+(L.transverse.length+L.positive.length+L.negative.length) ∧
    (assemblePort s k).graph.edges.card = pinEdgeCount S L.transverse.length L.positive.length L.negative.length+
      (L.transverse.length+L.positive.length+L.negative.length)+2 := by
  dsimp only
  constructor
  · unfold assemblePort portNumber; dsimp only; omega
  · simpa [assemblePort,relabel] using port_graph_distinct (portLists s (2^(k+7)))
      (portGraphScale (portLists s (2^(k+7))) (1/(2:ℚ)^k))

theorem make_port_returns (θ ρ ε : ℚ) (h₀ : 0≤θ) (h₁ : θ≤1) (hρ : |ρ|≤100) :
    let k := tolerancePower (200/ε)
    ∃ s G, makePort θ ρ ε = some G ∧ G=assemblePort s k ∧
      calibratePort θ ρ (k+9) = some s ∧ ‖s.effective-portTarget θ ρ‖ ≤ 273/(2:ℝ)^(k+9) := by
  dsimp only
  obtain ⟨s,read,bound⟩ := calibrated_port_operator θ ρ ((tolerancePower (200/ε))+9) h₀ h₁ hρ
  exact ⟨s,_,by simp [makePort,read],rfl,read,bound⟩
end HYM072
