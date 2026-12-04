import Formal.FormulaCompiler
import Mathlib.Data.List.FinRange
namespace HYM072.Circuit

def wordOracle (words : κ→Expr ι) (f : ι→ℕ) (o : κ→ℕ) (scratch : ℕ) (ids : List κ) : List Gate :=
  ids.flatMap fun i => (words i).xorInto f scratch (o i)

def swapPair (a b : ℕ) : List Gate := [.controlled a b,.controlled b a,.controlled a b]

def inPlace (F : Fin n→Expr (Fin n)) : List Gate :=
  let left := fun i : Fin n => i.val
  let right := fun i : Fin n => n+i.val
  let ids := List.finRange n
  wordOracle F left right (2*n) ids ++ wordOracle F right left (2*n) ids ++
    ids.flatMap fun i => swapPair (left i) (right i)
end HYM072.Circuit
