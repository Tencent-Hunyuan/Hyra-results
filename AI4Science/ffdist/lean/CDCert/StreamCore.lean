/- Streaming whole-certificate checker, executable core (Mathlib-free): the plan check (matrix well-formedness,
every symmetry witness, per-column cover) and the per-root fast check with header and footer. The IO loop that
calls `fastChunkFull` once per root, in root order, lives in CDStream.lean (trusted glue). -/
import CDCert.CoreAll
import CDCert.FastCore

namespace CDCert
namespace Fast

/-- Everything of `checkAll` except the chunks: WF, every listed root in range (v2, N2 optional fix: a padded
root list is rejected as in D), every listed symmetry checked, per-column cover. -/
def checkPlan (C : Cols) (cl : Bool) (keys roots : Array Nat) (G : List SymW) : Bool :=
  let isRoot := Array.ofFn (fun c : Fin C.n => roots.contains c.val)
  decide C.WF && roots.all (· < C.n) && G.all (symOK C cl keys) &&
  (List.range C.n).all (fun c => G.any (fun w => isRoot.getD (w.g.getD c 0) false))

/-- One root chunk with the fast checker: header, record stream (`Fast.chunk`), footer `E` + node count, exact end. -/
def fastChunkFull (M : Mx) (cl : Bool) (W : Nat) (keys : Array Nat) (nr : Nat) (token : List Nat) (position r : Nat)
    (data : ByteArray) : Bool :=
  headerOK cl W M.m M.k M.n nr position r token data &&
  match chunk M cl W data keys r with
  | none => false
  | some st => readLE data st.pos 1 == some 69 && readLE data (st.pos + 1) 8 == some st.nodes && st.pos + 9 == data.size

end Fast
end CDCert
