import Formal.PlacedPort
import Formal.Proof.PortInterface
import Formal.Proof.PortCoordinates
import Formal.Proof.MixedTheorem
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
set_option synthInstance.maxSize 4096
variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

private theorem work_edge_product {W P : Type*} [DecidableEq W] [Fintype W] [DecidableEq P] [Fintype P]
    (h : Interaction) (u v : W) :
    (edgeOp h ((Sum.inl u,Sum.inl v) : (W ⊕ P) × (W ⊕ P))).submatrix
      (fun z : Spin W × Spin P => Sum.elim z.1 z.2) (fun z => Sum.elim z.1 z.2) =
      edgeOp h (u,v) ⊗ₖ (1 : Matrix (Spin P) (Spin P) ℂ) := by
  ext ⟨x,a⟩ ⟨y,b⟩
  simp only [submatrix_apply,edgeOp,Sum.forall,Sum.elim_inl,Sum.elim_inr,
    reduceCtorEq,not_false_eq_true,true_implies,Sum.inl.injEq,kronecker_apply,one_apply]
  by_cases eq : a=b
  · subst b; simp
  · have ne : ¬ ∀ j, a j=b j := fun h => eq (funext h)
    simp [eq,ne]

theorem port_graph_decomposition (L : PortLists) (S : ℕ) :
    (graphOp fixedInteraction (portWithEdges L S)).submatrix
      (fun z : Spin (Fin 3) × Spin (PortPins L S) => Sum.elim z.1 z.2) (fun z => Sum.elim z.1 z.2) =
      mixOnProduct (S:=S) (3/4) (9/2) (-11/2) L.transverse.get L.positive.get L.negative.get +
        portIncident ⊗ₖ (1 : Matrix (Spin (PortPins L S)) (Spin (PortPins L S)) ℂ) := by
  have fresh (u v : Fin 3) : workEdge L S u v ∉ (portCore L S).edges := by
    intro h; obtain ⟨i,_,hx⟩ := Finset.mem_image.mp h
    rcases i with i|i|i|i <;> simp [workEdge,mixPair] at hx
  have dist : workEdge L S 0 1 ≠ workEdge L S 2 0 := by simp [workEdge]
  have graph : graphOp fixedInteraction (portWithEdges L S) =
      edgeOp fixedInteraction (workEdge L S 0 1) + edgeOp fixedInteraction (workEdge L S 2 0) +
      graphOp fixedInteraction (portCore L S) := by
    unfold graphOp
    dsimp only [portWithEdges]
    rw [Finset.sum_insert (by simp [dist,fresh]),Finset.sum_insert (fresh 2 0),add_assoc]
  rw [graph]
  simp only [Matrix.submatrix_add,Pi.add_apply,workEdge,work_edge_product,portIncident,add_kronecker,
    mixOnProduct,palette_is_fixed,portCore]
  abel

theorem port_graph_with_exterior (L : PortLists) (S : ℕ) (B : ℚ) (Y : Matrix (Bool × E) (Bool × E) ℂ) :
    let G : FixedPort := ⟨2+portNumber L S,relabel (portLabels L S) (portWithEdges L S),B⟩
    (portGraphMatrix G + Y ⊗ₖ (1 : QMatrix G.fresh)).submatrix
      (externalPortCoords L S E) (externalPortCoords L S E) =
        externalMix (mixOnProduct (S:=S) (3/4) (9/2) (-11/2) L.transverse.get L.positive.get L.negative.get)
          (portEnvironment Y) := by
  dsimp only
  simp only [Matrix.submatrix_add,Pi.add_apply]
  rw [placed_port_graph,placed_port_scalar,port_graph_decomposition]
  ext ⟨⟨x,e⟩,a⟩ ⟨⟨y,f⟩,b⟩
  simp only [externalMix,extendPin,portEnvironment,Matrix.submatrix_apply,Matrix.add_apply,
    moveSpectator,kronecker_apply,one_apply]
  by_cases ef : e=f <;> by_cases ab : a=b <;> simp [ef,ab] <;> ring

theorem port_environment_hermitian (Y : Matrix (Bool × E) (Bool × E) ℂ) (hy : Y.IsHermitian) :
    (portEnvironment Y).IsHermitian := by
  apply IsHermitian.add _ (port_centre_hermitian _ hy)
  simp [IsHermitian,conjTranspose_kronecker,port_incident_hermitian.eq]

private theorem sub_ground {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J] (p : J ≃ I) (A : Matrix I I ℂ) (h : A.IsHermitian) :
    matrixGround (A.submatrix p p) = matrixGround A := reindex_ground p.symm A h

set_option maxHeartbeats 2000000 in
theorem port_pinning_energy (s : PortSettings) (k : ℕ) (Y : Matrix (Bool × E) (Bool × E) ℂ) (hy : Y.IsHermitian) :
    let ν : ℚ := 1/2^k
    let L := portLists s (2^(k+7))
    let S := portGraphScale L ν
    let C := pinOffset S L.transverse.length L.positive.length L.negative.length (3/4) (9/2) (-11/2)
    let G := assemblePort s k
    let target := C+matrixGround (portNominalSystem L Y)
    target-(ν:ℝ) ≤ matrixGround (portGraphMatrix G + Y ⊗ₖ (1 : QMatrix G.fresh)) ∧
      matrixGround (portGraphMatrix G + Y ⊗ₖ (1 : QMatrix G.fresh)) ≤ target := by
  let ν : ℚ := 1/2^k
  let L := portLists s (2^(k+7))
  let S := portGraphScale L ν
  let B := portScalar s (2^(k+7)) S L
  let G := assemblePort s k
  let P := externalPortCoords L S E
  have res := (lemma_three_three (3/4) (9/2) (-11/2) ν (by norm_num) (by norm_num) (by norm_num)
    (by dsimp [ν]; positivity) L.transverse.get L.positive.get L.negative.get).2.2.2 E (portEnvironment Y)
    (port_environment_hermitian _ hy)
  have herm : (portGraphMatrix G + Y ⊗ₖ (1 : QMatrix G.fresh)).IsHermitian := by
    apply IsHermitian.add
    · ext ⟨⟨i,e⟩,a⟩ ⟨⟨j,f⟩,b⟩
      have hh := (graph_hermitian fixedInteraction (palette_is_fixed ▸ palette_hermitian _ _ _) G.graph).apply
        (Sum.elim (fun _ => i) a) (Sum.elim (fun _ => j) b)
      by_cases ef : e=f <;> simp [portGraphMatrix,conjTranspose_apply,ef,Ne.symm,hh]
    · simp [IsHermitian,conjTranspose_kronecker,hy.eq]
  have coords := sub_ground P _ herm
  have placed := port_graph_with_exterior L S B Y
  have coords := (congrArg matrixGround placed).symm.trans coords
  have nom : nominalFields L.transverse.get L.positive.get L.negative.get (3/4) (9/2) (-11/2) ⊗ₖ (1 : Matrix E E ℂ)+portEnvironment Y =
      portNominalSystem L Y := by rw [portEnvironment,portNominalSystem,add_kronecker,add_assoc]
  dsimp only at res ⊢
  push_cast at res
  rw [nom] at res
  have loss : (if L.positive.length=0 then (0:ℝ) else (ν:ℝ)) ≤ (ν:ℝ) := by split_ifs <;> dsimp [ν] <;> first | exact le_rfl | positivity
  exact ⟨((sub_le_sub_left loss _).trans res.1).trans_eq coords,coords.symm.le.trans res.2⟩
end HYM072
