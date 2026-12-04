import Formal.FractionPacket

namespace HYM072
namespace FractionPacket
open StackProgram BitArithmetic Encoding LabelReader Polynomial Turing
variable {J : Type} [DecidableEq J]

theorem fraction_packet_algorithm [Fintype J] (ids : List J) (nd : ids.Nodup) (all : ∀ j,j∈ids)
    (layout : FieldLayout (J × FractionPart)) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ vals rest,
      g (encodePacket ids vals rest)=rest++layout.write (fun p => fractionWords (vals p.1) p.2) := by
  sorry

end FractionPacket
end HYM072
