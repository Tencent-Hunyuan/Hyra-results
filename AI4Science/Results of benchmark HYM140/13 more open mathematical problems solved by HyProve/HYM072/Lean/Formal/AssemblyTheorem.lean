import Formal.OccurrenceGraph
namespace HYM072
noncomputable def requestMatrix {W : Type} [Fintype W] [DecidableEq W] (q : FieldRequest W) :=
  atSite q.site (portTarget q.theta q.rho)

end HYM072
