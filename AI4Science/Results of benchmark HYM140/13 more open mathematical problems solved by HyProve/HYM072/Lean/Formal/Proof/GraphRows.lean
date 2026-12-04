import Formal.GraphRows
import Formal.Proof.GroundOrder
import Formal.Proof.Graph
import Mathlib.Tactic
namespace HYM072
open Matrix

theorem row_sum_ground_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (herm : A.IsHermitian) (K : ℝ) (bound : ∀ i, ∑ j,‖A i j‖≤K) :
    |matrixGround A|≤K := by
  let l := matrixGround A
  have member := (matrixGround_isLeast A herm).1
  have ev : Module.End.HasEigenvalue A.toLin' (l:ℂ) := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum,Matrix.spectrum_toLin']
    exact (spectrum.algebraMap_mem_iff ℂ).mpr member
  obtain ⟨i,near⟩ := eigenvalue_mem_ball ev
  rw [mem_closedBall_iff_norm] at near
  have h := norm_sub_le (l:ℂ) (A i i)
  have tri := norm_add_le ((l:ℂ)-A i i) (A i i)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at tri
  have row := bound i
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)] at near
  linarith

theorem single_edge_row {V : Type*} [Fintype V] [DecidableEq V] (h : Interaction) (u v : V)
    (ne : u≠v) (x : Spin V) :
    (∑ y, ‖edgeOp h (u,v) x y‖)=∑ p, ‖h (x u,x v) p‖ := by
  let E := edgeCoordinates u v ne
  have entry (y : Spin V) : edgeOp h (u,v) x y =
      (if (E x).2=(E y).2 then h (x u,x v) (E y).1 else 0) := by
    have condition : (∀ i, i≠u → i≠v → x i=y i) ↔ (E x).2=(E y).2 := by
      constructor
      · intro H; funext i; exact H i i.property.1 i.property.2
      · intro H i a b; exact congrFun H ⟨i,a,b⟩
    simp [edgeOp,condition,E,edgeCoordinates]
  simp_rw [entry]
  rw [← E.symm.sum_comp]
  simp [Fintype.sum_prod_type,apply_ite norm]

theorem graph_row_bound {V : Type*} [Fintype V] [DecidableEq V] (h : Interaction) (G : OrderedGraph V)
    (K : ℝ) (bound : ∀ i, ∑ j,‖h i j‖≤K) (x : Spin V) :
    (∑ y,‖graphOp h G x y‖)≤G.edges.card*K := by
  calc
    _ ≤ ∑ y, ∑ e∈G.edges, ‖edgeOp h e x y‖ := Finset.sum_le_sum fun y _ => by
      simp only [graphOp,Matrix.sum_apply]; exact norm_sum_le _ _
    _ = ∑ e∈G.edges, ∑ y, ‖edgeOp h e x y‖ := Finset.sum_comm
    _ ≤ ∑ _∈G.edges,K := Finset.sum_le_sum fun e he => by
      rw [single_edge_row h _ _ (G.loopFree e he)]; apply bound
    _ = _ := by simp

theorem graph_ground_range {V : Type*} [Fintype V] [DecidableEq V] (h : Interaction) (hh : h.IsHermitian)
    (G : OrderedGraph V) (K : ℝ) (bound : ∀ i, ∑ j,‖h i j‖≤K) :
    |matrixGround (graphOp h G)|≤G.edges.card*K := by
  exact row_sum_ground_bound _ (graph_hermitian h hh G) _ (graph_row_bound h G K bound)

theorem graph_ground_entry_error {V : Type*} [Fintype V] [DecidableEq V] (h H : Interaction)
    (hh : h.IsHermitian) (hH : H.IsHermitian) (G : OrderedGraph V) (ε : ℝ) (bound : ∀ i j,‖H i j-h i j‖≤ε) :
    |matrixGround (graphOp H G)-matrixGround (graphOp h G)|≤4*G.edges.card*ε := by
  have each (A B : Interaction) (ha : A.IsHermitian) (hb : B.IsHermitian)
      (localB : ∀ i j, ‖B i j-A i j‖≤ε) :
      matrixGround (graphOp A G) - 4*G.edges.card*ε ≤ matrixGround (graphOp B G) := by
    let δ := (4:ℝ)*G.edges.card*ε
    have E := graph_ground_range (B-A) (hb.sub ha) G (4*ε) (fun i => by
      apply (Finset.sum_le_sum fun j (_ : j∈(Finset.univ : Finset (Bool×Bool))) => localB i j).trans
      simp)
    have sub : graphOp (B-A) G=graphOp B G-graphOp A G := by
      ext x y
      simp only [graphOp,Matrix.sum_apply,Matrix.sub_apply,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro e he
      simp [edgeOp]; split_ifs <;> simp
    have lo : -δ ≤ matrixGround (graphOp (B-A) G) := by
      have := (abs_le.mp E).1; dsimp [δ]; linarith
    have ps := (ground_order_iff _ (graph_hermitian _ (hb.sub ha) G) _).mp lo
    have aH := graph_hermitian _ ha G
    have bH := graph_hermitian _ hb G
    have hshift := (isHermitian_one (n:=Spin V) (α:=ℂ)).smul (show IsSelfAdjoint δ from rfl)
    rw [sub,neg_smul] at ps
    rw [← matrixGround_sub_scalar _ aH]
    apply ground_monotone _ _ (aH.sub hshift) bH
    convert ps using 1 <;> abel
  rw [abs_le]
  constructor
  · linarith only [each h H hh hH bound]
  · have rev (i j) := (norm_sub_rev ..).le.trans (bound i j)
    linarith only [each H h hH hh rev]
end HYM072
