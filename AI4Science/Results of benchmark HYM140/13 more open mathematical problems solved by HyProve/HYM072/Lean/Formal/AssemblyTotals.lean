import Formal.WireListing
import Formal.RecordBounds
import Formal.AffineFields
namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles
def totalWord (f : Kind → WordExpr R) : WordExpr R :=
  let add := WordExpr.bin (I:=R) .add
  let mul := WordExpr.bin (I:=R) .mul
  add (mul (.input (atKey .singles)) (f .single)) (mul (.input (atKey .pairs))
    (add (add (mul (mul (.numeral 2) (.input (work .k))) (f .clamp)) (f .left)) (f .right)))
def cacheWord (t : Kind) (i : TileField) : WordExpr R := .input (.slot (tileKey t i))
def boundaryWord : WordExpr R := .bin .add (.bin .add (.input (atKey .nodes)) (.bin .mul (.numeral 2) (.input (atKey .pairs))))
  (totalWord (fun t => cacheWord t .fresh))
def edgesWord : WordExpr R := .bin .add (.bin .mul (.numeral 3) (.input (atKey .pairs))) (totalWord (fun t => cacheWord t .edges))
def offsetFor (t : Kind) : RatioExpr R := ⟨cacheWord t .offP,cacheWord t .offN,cacheWord t .offD⟩
def correction (K k m M : ℕ) : ℚ := totalByKind m M K (fun t => (tilePort K k t).offset)+M*chainChi (chainScale K)
def shiftRatio : RatioExpr R :=
  let nat (w : WordExpr R) := RatioExpr.ofWord w
  let mul := RatioExpr.mul (I:=R)
  let add := RatioExpr.add (I:=R)
  let M := nat (.input (atKey .pairs))
  let m := nat (.input (atKey .singles))
  let K := nat (.input (work .k))
  let chain := formulaWords (fun i => if i=0 then K else M) chainShiftFormula
  add (add (mul m (offsetFor .single)) (mul M (add (add (mul (mul (nat (.numeral 2)) K) (offsetFor .clamp)) (offsetFor .left)) (offsetFor .right)))) chain
def alphaRatio : RatioExpr R := formulaWords (fun _ => RatioExpr.ofWord (.input (work .k))) alphaFormula
def errorRatio : RatioExpr R := (alphaRatio.mul gapRatio).mul ((RatioExpr.ofWord (.numeral 16)).reciprocal)
def codeBank (z : OccWire) := Function.update (assembledBank z) (workKey .offset) (wordNat (initialBoundary z (countK z) (outerExp z)))
end HYM072.AssemblyInput
