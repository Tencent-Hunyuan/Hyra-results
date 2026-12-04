import Formal.PlacedField
import Formal.Proof.AttachPort
import Formal.Proof.Spectator
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
variable {W : Type} [Fintype W] [DecidableEq W]

private theorem old_edge_extended (h : Interaction) (e : W × W) (n : ℕ) :
    edgeOp h ((Sum.inl e.1,Sum.inl e.2) : (W ⊕ Fin n) × _) = extendOld n (edgeOp h e) := by
  ext x y
  have test : (∀ i : W ⊕ Fin n, i≠.inl e.1 → i≠.inl e.2 → x i=y i) ↔
      (∀ i, i≠e.1 → i≠e.2 → x (.inl i)=y (.inl i)) ∧
        (fun i => x (.inr i))=(fun i => y (.inr i)) := by
    simp [Sum.forall,funext_iff]
  simp only [extendOld,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply]
  change (if ∀ i : W ⊕ Fin n, i≠.inl e.1 → i≠.inl e.2 → x i=y i then _ else 0) =
    (if ∀ i, i≠e.1 → i≠e.2 → x (.inl i)=y (.inl i) then _ else 0) *
    (if (fun i => x (.inr i))=(fun i => y (.inr i)) then 1 else 0)
  split_ifs <;> try simp only [mul_one,mul_zero,zero_mul] <;> first | rfl | (exfalso; tauto)

private theorem port_edge_equal {n : ℕ} (u : W) (e : (Unit ⊕ Fin n) × (Unit ⊕ Fin n))
    (x y : Spin (W ⊕ Fin n)) :
    let f := portInclusion u n
    let T := fun (s : Spin (W ⊕ Fin n)) (v : spectators u) => s (.inl v.val)
    edgeOp fixedInteraction (mapPair f e) x y =
      if T x=T y then edgeOp fixedInteraction e (x ∘ f) (y ∘ f) else 0 := by
  let f := portInclusion u n
  let T := fun (s : Spin (W ⊕ Fin n)) (v : spectators u) => s (.inl v.val)
  have outside (v : spectators u) (i : Unit ⊕ Fin n) : Sum.inl v.val ≠ f i := by
    cases i <;> simp [f,portInclusion,v.property]
  have test : (∀ i, i≠f e.1 → i≠f e.2 → x i=y i) ↔
      T x=T y ∧ (∀ i, i≠e.1 → i≠e.2 → x (f i)=y (f i)) := by
    constructor
    · intro h; constructor
      · funext v; exact h _ (outside v _) (outside v _)
      · intro i a b; exact h _ (f.injective.ne a) (f.injective.ne b)
    · rintro ⟨out,h⟩ (w|i) a b
      · by_cases eq : w=u
        · subst w; exact h (.inl ()) (fun eq => a (congrArg f eq)) (fun eq => b (congrArg f eq))
        · exact congrFun out ⟨w,eq⟩
      · exact h (.inr i) (fun eq => a (congrArg f eq)) (fun eq => b (congrArg f eq))
  change (if ∀ i, i≠f e.1 → i≠f e.2 → x i=y i then _ else 0) =
    if T x=T y then (if ∀ i, i≠e.1 → i≠e.2 → x (f i)=y (f i) then _ else 0) else 0
  by_cases h : ∀ i, i≠f e.1 → i≠f e.2 → x i=y i
  · obtain ⟨out,inside⟩ := test.mp h
    simp only [if_pos h,if_pos out,if_pos inside]
    rfl
  · by_cases out : T x=T y
    · have inside : ¬∀ i, i≠e.1 → i≠e.2 → x (f i)=y (f i) := fun v => h (test.mpr ⟨out,v⟩)
      simp only [if_neg h,if_pos out,if_neg inside]
    · simp only [if_neg h,if_neg out]

theorem placed_graph_decomposition (D : OrderedGraph W) (u : W) (G : FixedPort) :
    graphOp fixedInteraction (attachPort D u G) =
      extendOld G.fresh (graphOp fixedInteraction D)+placedField u G := by
  rw [attached_graph_sum]
  congr 1
  · simp_rw [old_edge_extended]
    ext x y
    simp [extendOld,graphOp,Matrix.sum_apply,kronecker_apply,Finset.sum_mul]
  · ext x y
    simp only [Matrix.sum_apply,port_edge_equal,placedField,submatrix_apply]
    let f := portInclusion u G.fresh
    let T := fun (s : Spin (W ⊕ Fin G.fresh)) (v : spectators u) => s (.inl v.val)
    have align (z : Spin (W ⊕ Fin G.fresh)) :
        Sum.elim (fun _ : Unit => z (.inl u)) (fun j => z (.inr j)) = z ∘ f := by
      funext i; cases i <;> rfl
    change (∑ e ∈ G.graph.edges, if T x=T y then edgeOp fixedInteraction e (x ∘ f) (y ∘ f) else 0) =
      if T x=T y then graphOp fixedInteraction G.graph _ _ else 0
    by_cases h : T x=T y
    · simp only [h,ite_true]
      change _ = graphOp fixedInteraction G.graph
        (Sum.elim (fun _ : Unit => x (.inl u)) (fun j => x (.inr j)))
        (Sum.elim (fun _ : Unit => y (.inl u)) (fun j => y (.inr j)))
      simpa only [align,graphOp,Matrix.sum_apply]
    · simp [h]
end HYM072
