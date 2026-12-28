/- Option D, executable core (Mathlib-free), part 2: a whole-certificate checker. It checks the symmetry
witnesses (column permutation g, detector permutation π, logical maps A, N) against the matrix, key invariance,
the per-column orbit cover, and an accepted chunk for EVERY root (with header and footer), in one function.
Soundness: CDCert/AllSound.lean (`checkAll_sound`, `checkAll_soundCl`). -/
import CDCert.Core

namespace CDCert

/-- A symmetry witness: column permutation `g` with inverse `gi`, detector permutation `p` with inverse `pi`,
and the rows of `A` (k × k) and `N` (k × m) as index lists, such that `L = (A·L + N·H) ∘ g` columnwise. -/
structure SymW where
  g : Array Nat
  gi : Array Nat
  p : Array Nat
  pinv : Array Nat
  A : Array (List Nat)
  N : Array (List Nat)

mutual
def CTrace.count : CTrace → Nat
  | .branch _ kids => 1 + CTrace.countList kids
  | _ => 1
def CTrace.countList : List CTrace → Nat
  | [] => 0
  | t :: ts => t.count + CTrace.countList ts
end

def readLE (data : ByteArray) (pos len : Nat) : Option Nat :=
  if pos + len ≤ data.size then
    some ((List.range len).foldr (fun k acc => acc * 256 + (data.get! (pos + k)).toNat) 0)
  else none

/-- CDLT2/CDLC1 header (63 bytes; integrity only, not needed for soundness). -/
def headerOK (cl : Bool) (W m k n nr position root : Nat) (token : List Nat) (data : ByteArray) : Bool :=
  let magic := if cl then [67, 68, 76, 67, 49] else [67, 68, 76, 84, 50]   -- "CDLC1" / "CDLT2"
  decide (data.size ≥ 63) &&
  (List.range 5).all (fun i => (data.get! i).toNat == magic.getD i 0) &&
  [(5, 2, W), (7, 4, m), (11, 4, k), (15, 4, n), (19, 4, nr), (23, 4, position), (27, 4, root)].all
    (fun (q, l, v) => readLE data q l == some v) &&
  decide (token.length = 32) && (List.range 32).all (fun i => (data.get! (31 + i)).toNat == token.getD i 0)

/-- One root chunk: header, verified record stream, footer `E` + node count, exact end. -/
def chunkFull (C : Cols) (touch : Array (List (Fin C.n))) (cl : Bool) (W : Nat) (keys : Array Nat) (nr : Nat)
    (token : List Nat) (position : Nat) (r : Fin C.n) (data : ByteArray) : Bool :=
  headerOK cl W C.m C.k C.n nr position r.val token data &&
  match checkChunk C touch cl W data keys r 63 with
  | none => false
  | some (t, q) => readLE data q 1 == some 69 && readLE data (q + 1) 8 == some t.count && q + 9 == data.size

/-- `f` and `fi` are mutually inverse permutations of `range n`. -/
def permOK (n : Nat) (f fi : Array Nat) : Bool :=
  (List.range n).all (fun c => decide (f.getD c 0 < n) && fi.getD (f.getD c 0) 0 == c) &&
  (List.range n).all (fun c => decide (fi.getD c 0 < n) && f.getD (fi.getD c 0) 0 == c)

/-- Index-list rows: right number, no duplicates, in range. -/
def rowsOK (rows bound : Nat) (a : Array (List Nat)) : Bool :=
  decide (a.size = rows) && (List.range rows).all (fun j => decide (a.getD j []).Nodup && (a.getD j []).all (· < bound))

def parity (l : List Nat) (s : List Nat) : Bool := (l.filter (fun x => s.contains x)).length % 2 == 1

/-- The symmetry checks for one witness: permutations, H action via supports, key invariance, and
(circuit only) the logical identity `L j c = (A·L + N·H) j (g c)`. -/
def symOK (C : Cols) (cl : Bool) (keys : Array Nat) (w : SymW) : Bool :=
  permOK C.n w.g w.gi && permOK C.m w.p w.pinv &&
  (List.range C.n).all (fun c =>
    let gc := w.g.getD c 0
    (C.supp.getD c []).all (fun d => (C.supp.getD gc []).contains (w.p.getD d 0)) &&
    (C.supp.getD gc []).all (fun e => (C.supp.getD c []).contains (w.pinv.getD e 0)) &&
    keys.getD gc 0 == keys.getD c 0) &&
  (cl || (rowsOK C.k C.k w.A && rowsOK C.k C.m w.N &&
    (List.range C.n).all (fun c =>
      let gc := w.g.getD c 0
      (List.range C.k).all (fun j =>
        (C.lab.getD c []).contains j ==
          xor (parity (w.A.getD j []) (C.lab.getD gc [])) (parity (w.N.getD j []) (C.supp.getD gc []))))))

/-- The whole certificate: well-formed matrix, every listed symmetry checked, every column mapped onto a
listed root by some listed symmetry, and an accepted chunk for every root (root position i ↔ chunk i). -/
def checkAll (C : Cols) (cl : Bool) (W : Nat) (keys roots : Array Nat) (G : List SymW) (token : List Nat)
    (chunks : Array ByteArray) : Bool :=
  let isRoot := Array.ofFn (fun c : Fin C.n => roots.contains c.val)
  let touch := C.touch
  decide C.WF && G.all (symOK C cl keys) &&
  (List.range C.n).all (fun c => G.any (fun w => isRoot.getD (w.g.getD c 0) false)) &&
  decide (chunks.size = roots.size) &&
  (List.range roots.size).all (fun i =>
    if h : roots.getD i 0 < C.n then
      chunkFull C touch cl W keys roots.size token i ⟨roots.getD i 0, h⟩ (chunks.getD i ByteArray.empty)
    else false)

end CDCert

namespace CDCert

/-- Column-map transfer check (S5): full matrix `F` (DEM signatures restricted to the claimed observables) to the
reduced matrix `R`. `kappa c` is the reduced column of full column `c` (`R.n` = dropped, zero image);
`P` rows (R.m): reduced detector r = sum of full detectors `P r`; `A` rows (F.k) over reduced logicals, `N` rows (F.k)
over full detectors, with `F.L = A·R.L·K + N·F.H`. -/
def transferOK (F R : Cols) (kappa : Array Nat) (P A N : Array (List Nat)) : Bool :=
  decide F.WF && decide R.WF && rowsOK R.m F.m P && rowsOK F.k R.k A && rowsOK F.k F.m N &&
  decide (kappa.size = F.n) &&
  (List.range F.n).all (fun c =>
    let kc := kappa.getD c 0
    let sR := if kc < R.n then R.supp.getD kc [] else []
    let lR := if kc < R.n then R.lab.getD kc [] else []
    decide (kc ≤ R.n) &&
    (List.range R.m).all (fun r => sR.contains r == parity (P.getD r []) (F.supp.getD c [])) &&
    (List.range F.k).all (fun j =>
      (F.lab.getD c []).contains j == xor (parity (A.getD j []) lR) (parity (N.getD j []) (F.supp.getD c []))))

end CDCert
