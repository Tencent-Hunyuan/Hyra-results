/-
Code/ExecQSetupV3Core.lean — Mathlib-free pure executable fast setup & shared precomputation for
`Code-Fast`:
 1. Direct-bit single-qubit matrix construction (`symColBits`, `buildMatBits`, `colOKBits`,
 `symSideBits`, `buildSideBits`, `sideOKBits`) — zero big-Nat parityAux allocations.
 2. Prefix-cached group closure (`groupOKF3`, `groupQOKF3`) — caches `w.g.extract 0 E.n` once per
 symmetry witness instead of repeating inside the O(|G|^3) loop.
 3. Shared precomputation wrapper (`mkPreQ6WrapShared`) — reuses `p6.fpre` instead of calling
 `mkPre M` twice.
All exact equalities/refinements to frozen `Code.Exec` (`colOK`, `sideOK`, `groupQOK`,
`ExecQP6.mkPreQ6Wrap`) are proved in `Code/FastQSetupV3.lean` with ZERO extra free hypotheses.
Pure total safe Lean 4 (zero unsafe/partial/extern/sorry/Id.run/let mut).
-/
import Code.ExecQ
import Code.ExecQSetupV2Core
import Code.ExecQP6

namespace CDCert.Code.ExecQSetupV3Core
open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF
open CDCert.Code.Exec CDCert.Code.ExecQSetupV2Core CDCert.Code.ExecQP6

/-! ## 1. Direct-bit column matrices (`full` mode and one-sided CSS `X`/`Z` mode) -/

/-- Exact single-qubit symplectic product for column `c = 3q + t` (`X_q`, `Y_q`, `Z_q`). -/
@[inline] def symColBits (c : Nat) (P : PB) : Bool :=
  (((c % 3 != 2) && P.z.testBit (c / 3)) != ((c % 3 != 0) && P.x.testBit (c / 3)))

/-- Canonical 3n-column search matrix built with direct bit tests (`= buildMat I (3*I.n) colB`). -/
def buildMatBits (I : Inst) : Cols :=
  ⟨I.gens.size, I.logs.size, 3 * I.n,
   (List.range (3 * I.n)).toArray.map (fun c =>
     (List.range I.gens.size).filter (fun a => symColBits c (I.gens.getD a pb0))),
   (List.range (3 * I.n)).toArray.map (fun c =>
     (List.range I.logs.size).filter (fun j => symColBits c (I.logs.getD j pb0)))⟩

/-- Direct-bit `colOK` check (`= frozen colOK I E`). -/
def colOKBits (I : Inst) (E : Cols) : Bool :=
  I.wf && decide E.WF && E.n == 3 * I.n && E.m == I.gens.size && E.k == I.logs.size &&
  (List.range E.n).all (fun c =>
    E.supp.getD c [] == (List.range E.m).filter (fun a => symColBits c (I.gens.getD a pb0)) &&
    E.lab.getD c [] == (List.range E.k).filter (fun j => symColBits c (I.logs.getD j pb0)))

/-- Exact single-qubit symplectic product for one-sided CSS column `q < I.n` (`b=false` -> `X_q`, `b=true` -> `Z_q`). -/
@[inline] def symSideBits (b : Bool) (q : Nat) (P : PB) : Bool :=
  if b then P.x.testBit q else P.z.testBit q

/-- Canonical one-sided CSS n-column search matrix built with direct bit tests. -/
def buildSideBits (I : Inst) (b : Bool) : Cols :=
  ⟨I.gens.size, I.logs.size, I.n,
   (List.range I.n).toArray.map (fun q =>
     (List.range I.gens.size).filter (fun a => symSideBits b q (I.gens.getD a pb0))),
   (List.range I.n).toArray.map (fun q =>
     (List.range I.logs.size).filter (fun j => symSideBits b q (I.logs.getD j pb0)))⟩

/-- Direct-bit `sideOK` check (`= frozen sideOK I b E`). -/
def sideOKBits (I : Inst) (b : Bool) (E : Cols) : Bool :=
  I.wf && decide E.WF && E.n == I.n && E.m == I.gens.size && E.k == I.logs.size &&
  (List.range E.n).all (fun q =>
    E.supp.getD q [] == (List.range E.m).filter (fun a => symSideBits b q (I.gens.getD a pb0)) &&
    E.lab.getD q [] == (List.range E.k).filter (fun j => symSideBits b q (I.logs.getD j pb0)))

/-! ## 2. Prefix-cached group closure (`groupOKF3` / `groupQOKF3`) -/

def groupOKF3 (E : Cols) (keys roots : Array Nat) (G : List SymW) : Bool :=
  let suppRows := Array.ofFn (fun c : Fin E.n => mkFlagRow E.m (E.supp.getD c.val []))
  let labRows := Array.ofFn (fun c : Fin E.n => mkFlagRow E.k (E.lab.getD c.val []))
  let prefixes := G.map (fun w => w.g.extract 0 E.n)
  G.all (symOKF E false keys suppRows labRows) &&
  G.any (fun w => (List.range E.n).all (fun c => w.g.getD c 0 == c)) &&
  G.all (fun a => G.all (fun b =>
    let comp := ((List.range E.n).map (fun c => a.g.getD (b.g.getD c 0) 0)).toArray
    prefixes.any (fun p => p == comp))) &&
  roots.all (· < E.n) &&
  (List.range E.n).all (fun c => G.any (fun w => roots.contains (w.g.getD c 0)))

def groupQOKF3 (E : Cols) (keys roots : Array Nat) (G : List SymW) (grp : Array Nat) (mem : Array (List Nat)) : Bool :=
  groupOKF3 E keys roots G && memOK E.n grp mem &&
  G.all (fun w => (List.range E.n).all (fun c =>
    let gc := grp.getD (w.g.getD c 0) 0
    (mem.getD (grp.getD c 0) []).all (fun c' => grp.getD (w.g.getD c' 0) 0 == gc) &&
    (mem.getD (grp.getD c 0) []).length == (mem.getD gc []).length))

/-! ## 3. Shared precomputation wrapper (`mkPreQ6WrapShared` = `mkPreQ6Wrap`) -/

def mkPreQ6WrapShared (M : Mx) (grp : Array Nat) (mem : Array (List Nat)) : PreQ6Wrap M :=
  if _ : 0 < M.m then
    if _ : 0 < M.n then
      let p6 := mkPreQ6 M grp mem
      if p6.ok32 then ⟨true, p6.fpre, some p6⟩ else ⟨false, p6.fpre, none⟩
    else ⟨false, mkPre M, none⟩
  else ⟨false, mkPre M, none⟩

end CDCert.Code.ExecQSetupV3Core
