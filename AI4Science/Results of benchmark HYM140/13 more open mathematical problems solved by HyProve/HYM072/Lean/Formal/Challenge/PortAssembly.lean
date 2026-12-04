import Formal.PortAssembly

namespace HYM072
open Matrix
open scoped Kronecker

theorem port_list_hamiltonian (s : PortSettings) (e : ℕ) (hd : 0<s.den) :
    let L := portLists s e
    let M : ℝ := e*s.den^2
    nominalFields L.transverse.get L.positive.get L.negative.get (3/4) (9/2) (-11/2) =
      atSite (0 : Fin 3) (integerAxial s) +
      atSite (1 : Fin 3) (localMediatorPin M (s.xNum/s.den)) +
      atSite (2 : Fin 3) (localMediatorPin M (s.zNum/s.den)) := by
  sorry

end HYM072
