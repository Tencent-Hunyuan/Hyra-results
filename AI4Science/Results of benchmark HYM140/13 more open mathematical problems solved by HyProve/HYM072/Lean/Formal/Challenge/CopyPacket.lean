import Formal.CopyPacket

namespace HYM072
namespace CopyEdges
open RegisterAction BitArithmetic Encoding Polynomial

theorem copy_packet_program : ∃ a : Action Reg, ∃ P : Polynomial ℕ,
    ∀ (base : Aux → Bits) (off edges : Bits) (a₀ b₀ : Fraction) (k m N L : ℕ),
    base .temp=[] → value (base .copies)=k → value (base .edgeCount)=m → value (base .size)=N →
    (∀ i,(store base (a₀.bits++b₀.bits) [] off edges.reverse i).length≤L) →
    ∃ t,Runs a (store base (a₀.bits++b₀.bits) [] off edges.reverse) t (P.eval L) ∧
      t (.aux .output)=packetBody m edges k a₀ b₀ ∧ value (t .remaining)=k*N := by
  sorry

end CopyEdges
end HYM072
