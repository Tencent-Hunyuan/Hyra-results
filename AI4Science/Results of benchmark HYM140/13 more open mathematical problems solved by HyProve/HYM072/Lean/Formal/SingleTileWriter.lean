import Formal.TileSchedule
namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan OccurrenceTiles PortEdgeRows
def tileShape (t : Kind) : ShapeInput R :=
  ⟨.input (.slot .den),.input (.slot (tileKey t .x)),.input (.slot (tileKey t .z)),
   .input (.slot (tileKey t .plus)),.input (.slot (tileKey t .minus)),.input (work .precision)⟩
def placeOne (t : Kind) (K k site : ℕ) (b : Bank) : Bank :=
  let base := value (b (workKey .offset))-(tilePort K k t).fresh
  let es := placedAt site base (tileRows K k t)
  Function.update (Function.update b (workKey .offset) (wordNat base)) (workKey .edgeBuffer)
    ((es.flatMap edgeField.write).reverse++b (workKey .edgeBuffer))
def edgeCaps (es : List EdgeLabel) (B : ℕ) : Prop := es.length≤B ∧ ∀ e∈es,e.1≤B ∧ e.2≤B
end HYM072.AssemblyInput
