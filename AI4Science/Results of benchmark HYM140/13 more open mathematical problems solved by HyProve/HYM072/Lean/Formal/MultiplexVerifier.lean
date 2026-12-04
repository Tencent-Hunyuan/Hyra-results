import Formal.LocalAcceptance
import Formal.GraphVerifierData
namespace HYM072
def multiplex {S W C : Type} (p : S→Bool × (W×C)→Bool × (W×C)) (q : Bool × (W×(S×C))) :
    Bool × (W×(S×C)) :=
  let r := p q.2.2.1 (q.1,q.2.1,q.2.2.2)
  (r.1,r.2.1,q.2.2.1,r.2.2)

def onPair {V : Type} [DecidableEq V] (u v : V) (ne : u≠v) {D : ℕ}
    (g : Bool×(Fin 4×Fin D) → Bool×(Fin 4×Fin D)) (q : Bool×(Spin V×Fin D)) : Bool×(Spin V×Fin D) :=
  let E := edgeCoordinates u v ne
  let x := E q.2.1
  let r := g (q.1,pairLabelsEquiv x.1,q.2.2)
  (r.1,E.symm (pairLabelsEquiv.symm r.2.1,x.2),r.2.2)
end HYM072
