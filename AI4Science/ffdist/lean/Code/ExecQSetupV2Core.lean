/-
Code/ExecQSetupV2Core.lean — Pure executable fast symmetry/group setup check (`symOKF`, `groupOKF`,
`groupQOKF`), byte-for-byte identical to the executable section of `Code/FastQSetupV2.lean` (22ec73ce,
 CLEAN), with zero Mathlib dependency for `lake build ffdist code-fast`.
Pure total safe Lean, 0 sorry.
-/
import Code.ExecQ

namespace CDCert.Code.ExecQSetupV2Core
open CDCert CDCert.TwoLevel.Exec CDCert.Code.Exec

def parityArr (row : ByteArray) : List Nat → Bool → Bool
  | [], acc => acc
  | x :: xs, acc => parityArr row xs (if row.get! x == 1 then !acc else acc)

def fillFlagRow (bound : Nat) : List Nat → ByteArray → ByteArray
  | [], b => b
  | x :: xs, b => fillFlagRow bound xs (if x < bound then b.set! x 1 else b)

def mkFlagRow (bound : Nat) (xs : List Nat) : ByteArray :=
  fillFlagRow bound xs (ByteArray.mk (Array.replicate bound 0))

def symOKF (C : Cols) (cl : Bool) (keys : Array Nat)
    (suppRows labRows : Array ByteArray) (w : SymW) : Bool :=
  permOK C.n w.g w.gi && permOK C.m w.p w.pinv &&
  (List.range C.n).all (fun c =>
    let gc := w.g.getD c 0
    let sgc := suppRows.getD gc ByteArray.empty
    let sc := suppRows.getD c ByteArray.empty
    (C.supp.getD c []).all (fun d => sgc.get! (w.p.getD d 0) == 1) &&
    (C.supp.getD gc []).all (fun e => sc.get! (w.pinv.getD e 0) == 1) &&
    keys.getD gc 0 == keys.getD c 0) &&
  (cl || (rowsOK C.k C.k w.A && rowsOK C.k C.m w.N &&
    (List.range C.n).all (fun c =>
      let gc := w.g.getD c 0
      let lc := labRows.getD c ByteArray.empty
      let lgc := labRows.getD gc ByteArray.empty
      let sgc := suppRows.getD gc ByteArray.empty
      (List.range C.k).all (fun j =>
        (lc.get! j == 1) ==
          xor (parityArr lgc (w.A.getD j []) false) (parityArr sgc (w.N.getD j []) false)))))

def groupOKF (E : Cols) (keys roots : Array Nat) (G : List SymW) : Bool :=
  let suppRows := Array.ofFn (fun c : Fin E.n => mkFlagRow E.m (E.supp.getD c.val []))
  let labRows := Array.ofFn (fun c : Fin E.n => mkFlagRow E.k (E.lab.getD c.val []))
  G.all (symOKF E false keys suppRows labRows) &&
  G.any (fun w => (List.range E.n).all (fun c => w.g.getD c 0 == c)) &&
  G.all (fun a => G.all (fun b =>
    let comp := ((List.range E.n).map (fun c => a.g.getD (b.g.getD c 0) 0)).toArray
    G.any (fun w => w.g.extract 0 E.n == comp))) &&
  roots.all (· < E.n) &&
  (List.range E.n).all (fun c => G.any (fun w => roots.contains (w.g.getD c 0)))

def groupQOKF (E : Cols) (keys roots : Array Nat) (G : List SymW) (grp : Array Nat) (mem : Array (List Nat)) : Bool :=
  groupOKF E keys roots G && memOK E.n grp mem &&
  G.all (fun w => (List.range E.n).all (fun c =>
    let gc := grp.getD (w.g.getD c 0) 0
    (mem.getD (grp.getD c 0) []).all (fun c' => grp.getD (w.g.getD c' 0) 0 == gc) &&
    (mem.getD (grp.getD c 0) []).length == (mem.getD gc []).length))

end CDCert.Code.ExecQSetupV2Core
