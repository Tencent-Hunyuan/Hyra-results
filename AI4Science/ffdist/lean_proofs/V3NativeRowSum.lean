/- Proof-only GF(2) row denoted by fixed-byte XOR detector indices. -/
import V3NativePack
import V3NativeStateProof

open Matrix

namespace CDCert.V3.Native
open CDCert Fast TwoLevel

/-- Out-of-range indices denote zero only in this proof object. Runtime
 acceptance separately validates every separator index. -/
def detectorRow (E : Cols) (d : Nat) : Fin E.n → ZMod 2 :=
  if hd : d < E.m then E.toMat.H ⟨d, hd⟩ else 0

def xorRowBytes (E : Cols) (data : ByteArray) (width base : Nat) :
    Nat → Fin E.n → ZMod 2
  | 0 => 0
  | j + 1 => detectorRow E (idAt data width base j) + xorRowBytes E data width base j

 theorem xorRowBytes_closed (E : Cols) (data : ByteArray) (width base count : Nat)
    (y : Finset (Fin E.n)) (hy : E.toMat.H *ᵥ ind y = 0) :
    dotProduct (xorRowBytes E data width base count) (ind y) = 0 := by
  induction count with
  | zero => simp [xorRowBytes]
  | succ j ih =>
    rw [xorRowBytes, add_dotProduct, ih, add_zero]
    unfold detectorRow
    split
    · exact congrFun hy _
    · simp

 theorem syndrome_bit (E : Cols) {sel avail : Finset (Fin E.n)}
    (s : State) (hr : Rep E sel avail s) (d : Nat) (hd : d < E.m) :
    (s.synd.get! d == 1) = decide ((E.toMat.H *ᵥ ind sel) ⟨d, hd⟩ ≠ 0) := by
  have hs := hr.1.2.2.2.2.1 ⟨d, hd⟩
  change s.synd.get! d = if (E.toMat.H *ᵥ ind sel) ⟨d, hd⟩ ≠ 0 then 1 else 0 at hs
  rw [hs]
  by_cases h : (E.toMat.H *ᵥ ind sel) ⟨d, hd⟩ = 0 <;> simp [h]

 theorem xorRowBytes_synd (E : Cols) {sel avail : Finset (Fin E.n)}
    (s : State) (hr : Rep E sel avail s) (data : ByteArray) (width base count : Nat)
    (hids : ∀ j < count, idAt data width base j < E.m) :
    decide (dotProduct (xorRowBytes E data width base count) (ind sel) ≠ 0) =
      xorSyndBytes s data width base count := by
  induction count with
  | zero => simp [xorRowBytes, xorSyndBytes]
  | succ j ih =>
    have hd := hids j (by omega)
    rw [xorRowBytes, add_dotProduct, Cols.zmod2_add_ne, xorSyndBytes,
      ih (fun k hk => hids k (by omega))]
    congr 1
    rw [detectorRow, dif_pos hd]
    exact (syndrome_bit E s hr _ hd).symm

 theorem xorRowBytes_odd (E : Cols) {sel avail : Finset (Fin E.n)}
    (s : State) (hr : Rep E sel avail s) (data : ByteArray) (width base count : Nat)
    (hids : ∀ j < count, idAt data width base j < E.m)
    (hodd : xorSyndBytes s data width base count = true) :
    dotProduct (xorRowBytes E data width base count) (ind sel) ≠ 0 := by
  exact of_decide_eq_true ((xorRowBytes_synd E s hr data width base count hids).trans hodd)

#print axioms xorRowBytes_closed
#print axioms xorRowBytes_synd
#print axioms xorRowBytes_odd

end CDCert.V3.Native
