import Formal.PlacedPort
import Formal.PortResources
namespace HYM072

def portInclusion {W : Type*} (u : W) (n : ℕ) : (Unit ⊕ Fin n) ↪ (W ⊕ Fin n) where
  toFun := Sum.map (fun _ => u) id
  inj' := Sum.map_injective.mpr ⟨fun _ _ _ => Subsingleton.elim ..,Function.injective_id⟩

/-- Only the centre is identified with an existing vertex. -/
def attachPort {W : Type*} [DecidableEq W] (D : OrderedGraph W) (u : W) (G : FixedPort) :
    OrderedGraph (W ⊕ Fin G.fresh) where
  edges := D.edges.map (mapPair Function.Embedding.inl) ∪ G.graph.edges.map (mapPair (portInclusion u G.fresh))
  loopFree := by
    intro e he
    rcases Finset.mem_union.mp he with old|new
    · obtain ⟨x,h,rfl⟩ := Finset.mem_map.mp old
      exact fun eq => D.loopFree x h (Sum.inl.inj eq)
    · obtain ⟨x,h,rfl⟩ := Finset.mem_map.mp new
      exact fun eq => G.graph.loopFree x h ((portInclusion u G.fresh).injective eq)

def attachedCoords {W : Type*} [DecidableEq W] (u : W) (n : ℕ) :
    Spin (W ⊕ Fin n) ≃ (Bool × Spin {v : W // v≠u}) × Config n :=
  (Equiv.sumArrowEquivProdArrow W (Fin n) Bool).trans ((splitAtEquiv u).prodCongr (Equiv.refl _))
end HYM072
