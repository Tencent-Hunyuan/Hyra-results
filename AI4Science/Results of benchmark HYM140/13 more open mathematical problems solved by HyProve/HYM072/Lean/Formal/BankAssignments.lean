import Formal.AssemblyScales
namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan

variable {I J D : Type}

def reindexWord (f : I → J) : WordExpr I → WordExpr J
  | .constant bs => .constant bs
  | .input i => .input (f i)
  | .bin op p q => .bin op (reindexWord f p) (reindexWord f q)

def bankBatch (source : I → Public) (dest : D → Public) (terms : D → WordExpr I) (b : Bank) : List D → Bank
  | [] => b
  | d::ds => Function.update (bankBatch source dest terms b ds) (dest d) (wordNat ((terms d).eval (fun i => value (b (source i)))))
end HYM072.AssemblyInput
