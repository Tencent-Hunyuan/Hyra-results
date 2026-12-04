import Formal.FormulaCompiler
import Init.Data.BitVec.Bitblast
namespace HYM072.Circuit

def carryExpr (bits : ℕ→Expr ι) (c : BitVec w) (cin : Bool) : ℕ→Expr ι
  | 0 => .const cin
  | i+1 => .bin (if c.getLsbD i then .disj else .conj) (bits i) (carryExpr bits c cin i)

def addBit (bits : ℕ→Expr ι) (c : BitVec w) (i : ℕ) : Expr ι :=
  .bin .xor (bits i) (.bin .xor (.const (c.getLsbD i)) (carryExpr bits c false i))

def lessConst (bits : ℕ→Expr ι) (w c : ℕ) : Expr ι :=
  if c<2^w then .neg (carryExpr bits (~~~(BitVec.ofNat w c)) true w) else .const true

def inInterval (bits : ℕ→Expr ι) (w lo hi : ℕ) : Expr ι :=
  .bin .conj (.neg (lessConst bits w lo)) (lessConst bits w hi)
end HYM072.Circuit
