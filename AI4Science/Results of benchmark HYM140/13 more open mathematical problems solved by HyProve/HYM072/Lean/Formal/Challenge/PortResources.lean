import Formal.PortResources

namespace HYM072

theorem port_lists_budget (s : PortSettings) (k : ℕ) (den : s.den=2^(k+9))
    (hx : s.xNum ≤ s.den^2+1) (hz : s.zNum ≤ 11*s.den)
    (hp : s.plus≤84) (hm : s.minus≤18) :
    let L := portLists s (2^(k+7))
    L.transverse.length+L.positive.length+L.negative.length ≤ portListBudget (2^k) := by
  sorry


theorem port_scale_budget (L : PortLists) (b : ℕ) (hb : 0<b)
    (hs : L.transverse.length+L.positive.length+L.negative.length≤portListBudget b) :
    portGraphScale L (1/(b:ℚ)) ≤ portScaleBudget b := by
  sorry


theorem calibrated_port_graph_size (s : PortSettings) (k : ℕ) (den : s.den=2^(k+9))
    (hx : s.xNum ≤ s.den^2+1) (hz : s.zNum ≤ 11*s.den) (hp : s.plus≤84) (hm : s.minus≤18) :
    (assemblePort s k).fresh ≤ portVertexBudget (2^k) ∧
    (assemblePort s k).graph.edges.card ≤ portEdgeBudget (2^k) := by
  sorry

end HYM072
