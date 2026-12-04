import Formal.RangeWriter
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open FramedMachine (frame)
def packList (A : Format) : List A.Val→Bits
  | [] => []
  | a::xs => frame (A.bits a) (packList A xs)
abbrev sequence (A : Format) : Format := ⟨List A.Val,packList A⟩
def quotedWord (w : Bits) := w.flatMap (fun b => [true,b])
inductive ScanPart | tag | data deriving DecidableEq,Fintype
def marker : BitStreams.Trans ScanPart where
  next p b := match p with | .tag => if b then .data else .tag | .data => .tag
  left p b := match p with | .tag => if b then noneOut else oneOut true | .data => noneOut
  right _ _ := noneOut
end HYM072.PolynomialMaps
