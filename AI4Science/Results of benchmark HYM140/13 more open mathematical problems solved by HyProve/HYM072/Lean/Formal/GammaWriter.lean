import Formal.WordConversion
import Mathlib.Data.Nat.Log

namespace HYM072
namespace BinaryWriter
open StackProgram

def doubleScratch : Cmd :=
  .seq (consume .scratch (.seq (put .input true) (put .input true)))
    (consume .input (put .scratch true))

def roundPower : Cmd :=
  .seq (.op (pop .input))
    (.seq countInput (.seq (put .scratch true)
      (.seq (consume .counter doubleScratch) (consume .scratch (put .output true)))))

end BinaryWriter
end HYM072
