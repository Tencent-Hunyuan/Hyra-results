import Formal.LongDivision
namespace HYM072
namespace BitArithmetic
open StackProgram

def divSwap : MulSlot → MulSlot | .digits => .factor | .factor => .digits | k => k
def swapInputs : Allocation MulSlot MulSlot where
  slot := divSwap
  source k := some (divSwap k)
  lookup j k := by cases j <;> cases k <;> decide

def returnWord (s : MulSlot) : MulCmd := .seq (pour s [.temp]) (pour .temp [.output])

def divisorPositive : MulCmd :=
  .seq (pour .digits [.temp]) (.seq (pour .temp [.digits,.duplicate]) ((scan binaryDifference).allocate adderSlots))

def positiveDivision (rem : Bool) : MulCmd :=
  .seq (divide.allocate swapInputs) (.seq (pour .digits [])
    (if rem then .seq (pour .factor []) (returnWord .acc) else .seq (pour .acc []) (returnWord .factor)))

def zeroDivision (rem : Bool) : MulCmd := .seq (pour .digits []) (if !rem then .seq (pour .factor []) (returnWord .acc) else .seq (pour .acc []) (returnWord .factor))

def quotientKernel (rem : Bool) : MulCmd := .seq divisorPositive
    (.branch Prod.fst (.seq (pour .rev []) (positiveDivision rem)) (.seq (pour .rev []) (zeroDivision rem)))

def quotientWord (rem : Bool) (x y : List Bool) :=
  if value y=0 then (if rem then x else []) else
    let qr := divideDigits x y
    if rem then qr.2 else qr.1

end BitArithmetic
end HYM072
