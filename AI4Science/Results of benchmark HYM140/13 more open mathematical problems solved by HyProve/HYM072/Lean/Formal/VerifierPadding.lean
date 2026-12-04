import Formal.UniformVerifier
namespace HYM072
/-- Idle witness and uniform registers in an execution of the padded program. -/
def spectatorProgram {W C D E : Type} (p : Bool × (W×C)→Bool × (W×C)) :
    Bool × ((W×D)×(C×E))→Bool × ((W×D)×(C×E)) := fun (b,(w,d),(c,e)) =>
  let y := p (b,w,c)
  (y.1,(y.2.1,d),(y.2.2,e))
end HYM072
