/-
CDCert/StreamSpec.lean — Pinned formal statements for the streaming whole-certificate fast checker.
Statements only. Shape as `checkAll`: one chunk per listed root, in root order;
here the chunks are an arbitrary function `chunk : ℕ → ByteArray` (where the bytes come from is irrelevant).
-/
import CDCert.Spec
import CDCert.Impl
import CDCert.StreamCore

open Matrix

namespace CDCert
namespace Fast

/-- **S9 (streaming, circuit).** A passed plan and an accepted fast chunk for every root position i (root
`roots[i]`) give `d(H,L) > W` for the reduced matrix the file denotes. -/
def Stmt_streamSound : Prop :=
  ∀ (C : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (token : List ℕ) (chunk : ℕ → ByteArray),
    checkPlan C false keys roots G = true →
    (∀ i < roots.size, fastChunkFull (ofCols C) false W keys roots.size token i (roots.getD i 0) (chunk i) = true) →
    C.toMat.DistGt W

/-- **S9′ (streaming, classical CDLC1).** -/
def Stmt_streamSoundCl : Prop :=
  ∀ (C : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (token : List ℕ) (chunk : ℕ → ByteArray),
    checkPlan C true keys roots G = true →
    (∀ i < roots.size, fastChunkFull (ofCols C) true W keys roots.size token i (roots.getD i 0) (chunk i) = true) →
    C.toMat.CodeDistGt W

/-- **S10 (streaming, from the full DEM matrix).** With a checked transfer from `F` to the reduced `C`. -/
def Stmt_streamFullSound : Prop :=
  ∀ (F C : Cols) (kappa : Array ℕ) (P A N : Array (List ℕ)) (W : ℕ) (keys roots : Array ℕ) (G : List SymW)
    (token : List ℕ) (chunk : ℕ → ByteArray),
    transferOK F C kappa P A N = true →
    checkPlan C false keys roots G = true →
    (∀ i < roots.size, fastChunkFull (ofCols C) false W keys roots.size token i (roots.getD i 0) (chunk i) = true) →
    F.toMat.DistGt W

end Fast
end CDCert
