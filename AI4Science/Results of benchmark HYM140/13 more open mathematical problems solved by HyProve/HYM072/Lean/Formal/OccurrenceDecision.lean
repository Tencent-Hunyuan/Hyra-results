import Formal.HeaderStage
import Formal.OccurrenceLists
import Formal.ThresholdReader
import Formal.ParserDecision
import Formal.Precheck
namespace HYM072
namespace ParserStage
open Encoding Polynomial

def occurrencePipeline (Q : Polynomial ℚ) (c : Cursor) : Option Cursor :=
  (((HeaderStage.header c).bind (listStep false)).bind (listStep true)).bind (ThresholdReader.passes Q)

def validTail (f : Encoding.Field A) (ok : A → Bool) (w : Bits) : Option Bits := do
  let (xs,t) ← f.list.read w
  if xs.all ok then some t else none

end ParserStage
end HYM072
