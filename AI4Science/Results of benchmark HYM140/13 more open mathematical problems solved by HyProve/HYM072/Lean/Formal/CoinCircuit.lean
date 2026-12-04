import Formal.CoinBits
import Formal.InPlaceCircuit
namespace HYM072
namespace CoinTable
open Circuit
def pairs : List (Fin 4×Fin 4) := (List.finRange 4).flatMap fun a => (List.finRange 4).map (a,·)

def rowCondition (T : CoinTable (2^R)) (k : Fin 4×Fin 4) : Expr (Fin (R+3)) :=
  .bin .conj (inInterval (rowBitExpr R) 2 k.1.val (k.1.val+1))
    (inInterval (coinBitExpr R) R (T.start k.1 k.2) (T.start k.1 k.2+T.count k.1 k.2))

def oldBit (R j : ℕ) : Expr (Fin (R+3)) :=
  if j<R then coinBitExpr R j else rowBitExpr R (j-R)

def movedBit (T : CoinTable (2^R)) (k : Fin 4×Fin 4) (j : ℕ) : Expr (Fin (R+3)) :=
  if j<R then
    if k.1=k.2 then addBit (fun i => .neg (coinBitExpr R i)) (BitVec.ofNat R (2*T.start k.1 k.2+T.count k.1 k.2)) j
    else addBit (coinBitExpr R) (BitVec.ofNat R (2^R+T.start k.2 k.1-T.start k.1 k.2)) j
  else .const (k.2.val.testBit (j-R))

def partnerBit (T : CoinTable (2^R)) (j : ℕ) : Expr (Fin (R+3)) :=
  pairs.foldr (fun k prev => selectExpr (T.rowCondition k) (T.movedBit k j) prev) (oldBit R j)

def gateControl (T : CoinTable (2^R)) : Expr (Fin (R+3)) :=
  let r : Expr (Fin (R+3)) := .input (outputWire R)
  selectExpr r (lessWord (oldBit R) T.partnerBit (R+2)) (lessWord T.partnerBit (oldBit R) (R+2))

def gateBit (T : CoinTable (2^R)) (j : Fin (R+3)) : Expr (Fin (R+3)) :=
  if j.val<R+2 then selectExpr T.gateControl (T.partnerBit j) (.input j)
  else .bin .xor (.input j) T.gateControl

def reversibleProgram (T : CoinTable (2^R)) : List Gate := inPlace T.gateBit
end CoinTable
end HYM072
