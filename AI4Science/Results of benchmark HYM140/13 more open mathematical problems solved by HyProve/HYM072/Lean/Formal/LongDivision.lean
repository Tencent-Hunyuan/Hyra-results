import Formal.BinaryProduct
namespace HYM072
namespace BitArithmetic
open StackProgram

/-- The quotient and remainder are both little-endian. The input is traversed from its high bit. -/
def divStep (d : List Bool) (qr : List Bool × List Bool) (b : Bool) : List Bool × List Bool :=
  let candidate := b::qr.2
  let delta := subtractDigits candidate d false
  ((!delta.1)::qr.1,if delta.1 then candidate else delta.2)

def partialDivision (d prefixBits : List Bool) := prefixBits.foldl (divStep d) ([],[])
def divideDigits (x d : List Bool) := partialDivision d x.reverse

def dividing : MulCmd :=
  .seq (pour .acc [.next,.temp]) (.seq (pour .temp [.acc])
    (.seq (pour .factor [.temp]) (.seq (pour .temp [.factor,.duplicate])
      (.seq ((scan binaryDifference).allocate adderSlots)
        (.seq (.op (.push .digits (fun v => !v.1)))
          (.branch Prod.fst (.seq (pour .next [.acc]) (pour .rev []))
                            (.seq (pour .rev [.acc]) (pour .next []))))))))

def divDigit : MulCmd := .seq (.op (.push .acc (fun v => v.2.1.getD false)))
  (.seq (.op (.load (fun _ => packBit none))) dividing)

def divide : MulCmd := .seq (pour .digits [.scanBits]) (foldStack .scanBits packBit (fun v => v.2.1.isSome) divDigit)

end BitArithmetic
end HYM072
