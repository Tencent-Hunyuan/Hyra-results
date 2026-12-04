import Formal.PortBatch

namespace HYM072
open Matrix
open scoped Kronecker
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

theorem batch_port_energy (D : OrderedGraph W) (ps : List (PortUse W)) (ε : ℝ)
    (valid : ∀ p∈ps, p.port.Realizes (portTarget p.theta p.rho) ε) :
    ∀ (Y : Matrix (Spin W) (Spin W) ℂ), Y.IsHermitian →
    let G := applyPorts D ps
    |matrixGround (graphOp fixedInteraction G.network.graph+liftAlong G.work Y)-
      ((G.offset:ℝ)+matrixGround (graphOp fixedInteraction D+Y+requestedFields ps))| ≤ ps.length*ε := by
  sorry

end HYM072
