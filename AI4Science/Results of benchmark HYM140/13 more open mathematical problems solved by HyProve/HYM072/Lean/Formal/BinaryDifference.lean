import Formal.BitArithmetic
namespace HYM072
namespace BitArithmetic

def binaryDifference : Transducer Bool where
  next c a b := ((!a) && b) || (c && !(a ^^ b))
  emit c a b := (a ^^ b) ^^ c

def subtractDigits (x y : List Bool) (borrow : Bool) := scanned binaryDifference (max x.length y.length) borrow x y

end BitArithmetic
end HYM072
