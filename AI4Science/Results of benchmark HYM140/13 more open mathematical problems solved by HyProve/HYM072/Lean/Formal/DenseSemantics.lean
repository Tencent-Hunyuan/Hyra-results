import Formal.DensePacket
import Formal.SignedSemantics
namespace HYM072.DenseRows
open Encoding PinRows
def anchorEdge {n : ℕ} (v : Fin n) : WitnessPair (Fin (n+1)) := ⟨0,v.succ,Fin.ne_of_lt v.succ_pos⟩
def matrixEdge {n : ℕ} (u v : Fin n) : WitnessPair (Fin (n+1)) :=
  if h : u<v then ⟨u.succ,v.succ,fun eq => (ne_of_lt h) (Fin.succ_injective _ eq)⟩ else anchorEdge v
def matrixTerm {n : ℕ} (J : Fin n→Fin n→ℚ) (k : Fin (n*n)) :=
  let (i,j) := finProdFinEquiv.symm k
  (if i<j then J i j else 0,matrixEdge i j)
def logicalListing (z : TIMWire) : PauliListing (z.1+1) :=
  ⟨List.ofFn (fun i : Fin z.1 => (|z.transverse i|,i.succ)),
   List.ofFn (fun i : Fin z.1 => (z.longitudinal i,anchorEdge i))++List.ofFn (matrixTerm z.bond)⟩
end HYM072.DenseRows
