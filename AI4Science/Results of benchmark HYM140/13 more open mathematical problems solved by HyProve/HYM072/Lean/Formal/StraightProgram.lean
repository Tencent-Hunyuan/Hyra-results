import Formal.ActionRead
namespace HYM072
namespace RegisterAction
open BitArithmetic Encoding

inductive Instruction (R : Type)
  | assign (d : R) (e : WordExpr R)
  | format (d : R) (f : FieldLayout R)
  | pour (src : R) (ds : List R) (distinct : ds.Nodup) (different : src∉ds)
  | uint (src dst : R) (ne : src≠dst)
  | sign (src dst : R) (ne : src≠dst)
  | length (src dst : R) (ne : src≠dst)
  | skipUnary (src : R)
  | push (dst : R) (b : Bool)

def replacePair [DecidableEq R] (s : Store R) (src dst : R) (rest field : Bits) := Function.update (Function.update s src rest) dst field

def Instruction.eval [DecidableEq R] (s : Store R) : Instruction R → Option (Store R)
  | .assign d e => some (Function.update s d (e.digits s))
  | .format d f => some (Function.update s d (f.write s))
  | .pour src ds _ _ => some (Function.update (prefixed ds (s src).reverse s) src [])
  | .uint src dst _ => (readUInt (s src)).map (fun (n,t) => replacePair s src dst t (payload n).reverse)
  | .sign src dst _ => (s src).head?.map (fun b => replacePair s src dst (s src).tail [b])
  | .length src dst _ => some (replacePair s src dst [] (s src).length.bits)
  | .skipUnary src => (readUnary (s src)).map (fun (_,t) => Function.update s src t)
  | .push dst b => some (Function.update s dst (b::s dst))

def straightEval [DecidableEq R] (p : List (Instruction R)) (s : Store R) := p.foldlM Instruction.eval s

def Implements [DecidableEq R] (a : Action R) (f : Store R → Option (Store R)) (P : Polynomial ℕ) :=
  ∀ s t N,(∀ r,(s r).length≤N) → f s=some t → Runs a s t (P.eval N)

end RegisterAction
end HYM072
