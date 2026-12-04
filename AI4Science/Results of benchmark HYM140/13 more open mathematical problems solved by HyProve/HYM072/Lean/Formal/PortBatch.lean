import Formal.PlacedField
namespace HYM072
open Matrix
structure PortUse (W : Type) where
  site : W
  theta : ℚ
  rho : ℚ
  port : FixedPort

structure PortOutput (W : Type) where
  network : FiniteGraph
  work : W ↪ network.Vertex
  offset : ℚ

def applyPorts {W : Type} [Fintype W] [DecidableEq W] (D : OrderedGraph W) : List (PortUse W) → PortOutput W
  | [] => ⟨⟨W,inferInstance,inferInstance,D⟩,Function.Embedding.refl W,0⟩
  | p::tail =>
    let prev := applyPorts D tail
    let g := attachPort prev.network.graph (prev.work p.site) p.port
    ⟨⟨prev.network.Vertex ⊕ Fin p.port.fresh,inferInstance,inferInstance,g⟩,
     prev.work.trans Function.Embedding.inl,p.port.offset+prev.offset⟩

noncomputable def liftAlong {W V : Type} (f : W ↪ V) (Y : Matrix (Spin W) (Spin W) ℂ) :
    Matrix (Spin V) (Spin V) ℂ := by
  classical
  exact fun x y => if ∀ i, i∉Set.range f → x i=y i then Y (x ∘ f) (y ∘ f) else 0

noncomputable def requestedFields {W : Type} [Fintype W] [DecidableEq W] (ps : List (PortUse W)) :=
  (ps.map fun p => atSite p.site (portTarget p.theta p.rho)).sum
end HYM072
