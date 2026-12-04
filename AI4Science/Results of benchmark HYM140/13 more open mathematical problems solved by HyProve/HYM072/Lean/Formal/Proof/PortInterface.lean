import Formal.PortInterface
import Formal.Proof.PortAssembly
import Formal.Proof.DoublePort
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

private theorem site_entries (A : Matrix Bool Bool ℂ) (u x z v y t : Bool) :
    atSite (0 : Fin 3) A (portSpin u x z) (portSpin v y t) = (if x=y ∧ z=t then A u v else 0) ∧
    atSite (1 : Fin 3) A (portSpin u x z) (portSpin v y t) = (if u=v ∧ z=t then A x y else 0) ∧
    atSite (2 : Fin 3) A (portSpin u x z) (portSpin v y t) = (if u=v ∧ x=y then A z t else 0) := by
  simp [atSite,portSpin,Fin.forall_fin_succ]

private theorem incident_entries (u x z v y t : Bool) :
    portIncident (portSpin u x z) (portSpin v y t) =
      (if z=t then fixedInteraction (u,x) (v,y) else 0) +
      (if x=y then fixedInteraction (z,u) (t,v) else 0) := by
  simp [portIncident,edgeOp,portSpin,Fin.forall_fin_succ]

theorem port_nominal_coordinates (s : PortSettings) (e : ℕ) (hd : 0<s.den)
    (Y : Matrix (Bool × E) (Bool × E) ℂ) :
    let M : ℝ := e*s.den^2
    let x : ℝ := s.xNum/s.den
    let z : ℝ := s.zNum/s.den
    (portNominalSystem (portLists s e) Y).submatrix (portWorkCoords E) (portWorkCoords E) =
      doublePort M x z (Y+integerAxial s ⊗ₖ (1 : Matrix E E ℂ)) := by
  dsimp only
  unfold portNominalSystem
  rw [port_list_hamiltonian s e hd]
  ext ⟨z,⟨u,⟨x,f⟩⟩⟩ ⟨t,⟨v,⟨y,g⟩⟩⟩
  simp only [Matrix.submatrix_apply,portWorkCoords,Equiv.coe_fn_mk,Matrix.add_apply,kronecker_apply,
    incident_entries,(site_entries ..).1,(site_entries ..).2.1,(site_entries ..).2.2,
    doublePort,portWithMediator,swapTwo,port_edge_entry,portCentre]
  change _ = _
  by_cases zt : z=t <;> by_cases uv : u=v <;> by_cases xy : x=y <;> by_cases fg : f=g <;>
    simp [one_apply,zt,uv,xy,fg,Prod.mk.injEq,portSpin,atSite,portIncident,edgeOp,Fin.forall_fin_succ] <;> ring

theorem port_centre_hermitian (Y : Matrix (Bool × E) (Bool × E) ℂ) (hy : Y.IsHermitian) :
    (portCentre Y).IsHermitian := by
  ext ⟨x,e⟩ ⟨y,f⟩
  have h := hy.apply (x 0,e) (y 0,f)
  have eq1 : (y 1=x 1) ↔ (x 1=y 1) := eq_comm
  have eq2 : (y 2=x 2) ↔ (x 2=y 2) := eq_comm
  by_cases s : x 1=y 1 <;> by_cases t : x 2=y 2 <;>
    simp [portCentre,conjTranspose_apply,s,t,eq1,eq2,h]

theorem port_incident_hermitian : portIncident.IsHermitian := by
  have hh : fixedInteraction.IsHermitian := palette_is_fixed ▸ palette_hermitian _ _ _
  exact (edge_hermitian _ hh _).add (edge_hermitian _ hh _)

end HYM072
