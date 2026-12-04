import Formal.CountedReader

namespace HYM072
namespace CountedReader
open Encoding

def itemTail (f : Encoding.Field A) (ok : A → Bool) (w : Bits) : Option Bits := do
  let (a,r) ← f.read w
  if ok a then some r else none

def listTail (f : Encoding.Field A) (ok : A → Bool) (w : Bits) : Option Bits := do
  let (k,r) ← readUInt w
  skip (itemTail f ok) k r

end CountedReader
end HYM072
