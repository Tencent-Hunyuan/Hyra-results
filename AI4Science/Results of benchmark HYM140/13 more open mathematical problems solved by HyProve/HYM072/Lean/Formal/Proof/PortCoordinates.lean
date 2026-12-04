import Formal.PortCoordinates
import Formal.Proof.PortConstruction
import Formal.Proof.MixHigh
import Formal.Proof.GraphLabels
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
set_option synthInstance.maxSize 4096
variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

theorem port_assignment_centre (L : PortLists) (S : ℕ) (x : Spin (Fin 3)) (a : Spin (PortPins L S)) :
    portAssignment L S x a (.inl ()) = x 0 := by
  have h := (portLabels L S).symm_apply_eq.mpr (port_labels_centre L S).symm
  unfold portAssignment; rw [h]; rfl

theorem fresh_assignment_iff (L : PortLists) (S : ℕ) (x y : Spin (Fin 3)) (a b : Spin (PortPins L S)) :
    (fun j => portAssignment L S x a (.inr j)) = (fun j => portAssignment L S y b (.inr j)) ↔
      x 1=y 1 ∧ x 2=y 2 ∧ a=b := by
  let P := portLabels L S
  have centre : P (.inl 0) = .inl () := port_labels_centre .. 
  have main : (fun j => portAssignment L S x a (.inr j)) = (fun j => portAssignment L S y b (.inr j)) ↔
      ∀ v : Fin 3 ⊕ PortPins L S, v ≠ .inl 0 → Sum.elim x a v=Sum.elim y b v := by
    constructor
    · intro h v hv
      have neq : P v ≠ .inl () := fun he => hv (P.injective (he.trans centre.symm))
      cases eq : P v with
      | inl q => exact False.elim (neq eq)
      | inr j =>
        have oth := congrFun h j
        change Sum.elim x a (P.symm (.inr j))=Sum.elim y b (P.symm (.inr j)) at oth
        simpa only [← eq,P.symm_apply_apply] using oth
    · intro h; funext j
      apply h (P.symm (.inr j))
      intro bad
      have eq := congrArg P bad
      simp [centre] at eq
  rw [main]
  constructor
  · intro h; exact ⟨h (.inl 1) (by simp),h (.inl 2) (by simp),funext (fun j => h (.inr j) (by simp))⟩
  · rintro ⟨hx,hy,rfl⟩ (j|j) h
    · fin_cases j <;> simp_all
    · rfl

theorem placed_port_scalar (L : PortLists) (S : ℕ) (B : ℚ) (Y : Matrix (Bool × E) (Bool × E) ℂ) :
    let G : FixedPort := ⟨2+portNumber L S,relabel (portLabels L S) (portWithEdges L S),B⟩
    (Y ⊗ₖ (1 : QMatrix G.fresh)).submatrix (externalPortCoords L S E) (externalPortCoords L S E) =
      (portCentre Y) ⊗ₖ (1 : Matrix (Spin (PortPins L S)) (Spin (PortPins L S)) ℂ) := by
  ext ⟨⟨x,e⟩,a⟩ ⟨⟨y,f⟩,b⟩
  simp only [Matrix.submatrix_apply,externalPortCoords,Equiv.coe_fn_mk,port_assignment_centre,
    kronecker_apply,one_apply,fresh_assignment_iff,portCentre]
  split_ifs <;> simp_all

theorem placed_port_graph (L : PortLists) (S : ℕ) (B : ℚ) :
    let G : FixedPort := ⟨2+portNumber L S,relabel (portLabels L S) (portWithEdges L S),B⟩
    (portGraphMatrix G (E:=E)).submatrix (externalPortCoords L S E) (externalPortCoords L S E) =
      extendPin E ((graphOp fixedInteraction (portWithEdges L S)).submatrix
        (fun z : Spin (Fin 3) × Spin (PortPins L S) => Sum.elim z.1 z.2) (fun z => Sum.elim z.1 z.2)) := by
  let P := portLabels L S
  have align (x : Spin (Fin 3)) (a : Spin (PortPins L S)) :
      (Equiv.arrowCongr P (Equiv.refl Bool)).symm (Sum.elim (fun _ : Unit => portAssignment L S x a (.inl ()))
        (fun j => portAssignment L S x a (.inr j))) = Sum.elim x a := by
    funext v
    change Sum.elim _ _ (P v) = _
    have same (q) : Sum.elim (fun _ : Unit => portAssignment L S x a (.inl ()))
      (fun j => portAssignment L S x a (.inr j)) q = portAssignment L S x a q := by cases q <;> rfl
    rw [same]; simp [portAssignment,P]
  ext ⟨⟨x,e⟩,a⟩ ⟨⟨y,f⟩,b⟩
  simp only [externalPortCoords,Equiv.coe_fn_mk,portGraphMatrix,Matrix.submatrix_apply,
    graph_relabel_matrix,reindex_apply,extendPin,moveSpectator,kronecker_apply,one_apply]
  by_cases ef : e=f
  · simp only [ef,ite_true,mul_one]; rw [align,align]
  · simp [ef]
end HYM072
