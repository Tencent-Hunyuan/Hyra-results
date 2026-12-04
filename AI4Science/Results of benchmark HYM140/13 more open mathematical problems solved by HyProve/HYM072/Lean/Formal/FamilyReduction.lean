import Formal.FamilySyntax
import Formal.WrapperCore
import Formal.Spectator

namespace HYM072
namespace FamilyTag
open Encoding

def numberedAlphabet (s p : ℕ) : Alphabet :=
  ⟨s,p,(fun t => decide (unpack t<s)),(fun t => decide (unpack t<p))⟩

def tagBytes (d i : ℕ) := List.replicate (d-(payload i).length) false++payload i

structure Operators (s p : ℕ) where
  one : Fin s → Matrix Bool Bool ℂ
  two : Fin p → Interaction
  oneHermitian : ∀ i,(one i).IsHermitian
  twoHermitian : ∀ i,(two i).IsHermitian

noncomputable def Operators.energy {s p : ℕ} (ops : Operators s p) (z : Instance (numberedAlphabet s p)) : ℝ :=
  let one := fun item : Single (numberedAlphabet s p) =>
    if h : unpack item.1.val<s ∧ item.2<z.1 then atSite (⟨item.2,h.2⟩ : Fin z.1) (ops.one ⟨_,h.1⟩) else 0
  let two := fun item : Pair (numberedAlphabet s p) =>
    if h : unpack item.1.val<p ∧ item.2.1<z.1 ∧ item.2.2<z.1 ∧ item.2.1≠item.2.2 then
      edgeOp (ops.two ⟨_,h.1⟩) ((⟨item.2.1,h.2.1⟩ : Fin z.1),⟨item.2.2,h.2.2.1⟩) else 0
  matrixGround ((z.2.1.map one).sum+(z.2.2.1.map two).sum)

end FamilyTag
end HYM072
