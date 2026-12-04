import Formal.SingleTileWriter
namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles PortEdgeRows

def nextFree (b : Bank) := value (b (workKey .offset))
def edgeState (b : Bank) (n : ℕ) (buf : Bits) :=
  Function.update (Function.update b (workKey .offset) (wordNat n)) (workKey .edgeBuffer) buf
def advance (K k : ℕ) (b : Bank) (xs : List Job) := edgeState b (nextFree b-freshSum K k xs)
  (((forwardRows K k (nextFree b) xs).flatMap edgeField.write).reverse++b (workKey .edgeBuffer))
def canonicalCursor (b : Bank) := b (workKey .offset)=wordNat (nextFree b)
def availableTiles (K k : ℕ) (b : Bank) :=
  (∀ t,tileValues (tileView b t) t K k) ∧ value (b .den)=2^(k+9) ∧ value (b (workKey .precision))=2^k
def fitsStream (K k : ℕ) (b : Bank) (xs : List Job) (B : ℕ) :=
  (∀ ys zs,xs=ys++zs → ∀ i,(start (advance K k b ys) i).length≤B) ∧
  edgeCaps (forwardRows K k (nextFree b) xs) B
end HYM072.AssemblyInput
