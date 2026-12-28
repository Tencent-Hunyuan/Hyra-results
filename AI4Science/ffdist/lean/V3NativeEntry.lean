import V3NativeNode
import V3NativeLeaf
import V3Fast32Setup
import V3Fast32Node
import V3Fast32Leaf
import V3Fast32Direct

namespace CDCert.V3.Native
open CDCert.Fast CDCert.TwoLevel.Exec

/-- Cached canonical preparation. All correctness fields are erased by compilation. -/
structure Prepared where
  E : Cols
  W : Nat
  keys : Array Nat
  roots : Array Nat
  G : List SymW
  out : List (List Nat)
  wf : E.WF
  permutations : G.all (fun g => permOK E.n g.g g.gi) = true
  M : Mx
  matrix_eq : M = ofCols E
  P : Pre
  pre_eq : P = mkPre M
  /-- Erased table-correctness evidence accompanies the optional packed view. -/
  fastPre : Option {packed : Fast32.Pre M.m M.n // Fast32.TablesOK M P packed}

/-- Dimension guards precede canonical table construction. Logical masks are
 exact Nat values and have no machine-word dimension limit. -/
def prepare (E : Cols) (W : Nat) (keys roots : Array Nat)
    (G : List SymW) (out : List (List Nat)) : Option Prepared :=
  if E.m < 65536 && E.n < 65536 && roots.size < 65536 &&
      G.length < 65536 && W < 2 ^ 31 then
    if hwf : E.WF then
      if hperm : G.all (fun g => permOK E.n g.g g.gi) = true then
        let M := ofCols E
        let P := mkPre M
        let packed := if P.maxTouch ≤ 32 && M.m ≤ 192 && M.k ≤ 64 then
            Fast32.mkChecked M P else none
        some ⟨E, W, keys, roots, G, out, hwf, hperm, M, rfl, P, rfl, packed⟩
      else none
    else none
  else none

def groupArrays (G : List SymW) : Array (Array Nat) := (G.map (·.g)).toArray

/-- A canonical cut can only be constructed with a successful frozen prepass
 witness. The witness is a proposition and has no runtime representation. -/
structure Cut (Q : Prepared) where
  rootId : Nat
  rootId_lt : rootId < Q.roots.size
  root_lt : Q.roots.getD rootId 0 < Q.E.n
  snap : Snap
  genuine : ∃ data fuel st,
    prepass1 Q.M Q.W (groupArrays Q.G) Q.out data Q.keys
      (Q.roots.getD rootId 0) fuel = some st ∧ snap ∈ st.cuts

/-- Check the complete TL1P header and replay its body. Returned snapshots are
 in producer task order, the reverse of the prepass's prepend-only cut list. -/
def prepareCuts (Q : Prepared) (rootId : Nat) (pre : ByteArray) (fuel : Nat) :
    Option (List (Cut Q)) :=
  if pre.size < 2 ^ 31 && fuel < 2 ^ 31 &&
      4 ≤ pre.size && pre.get! 0 == 84 && pre.get! 1 == 76 &&
      pre.get! 2 == 49 && pre.get! 3 == 80 then
    match rdv pre 4 with
    | none => none
    | some (headerRoot, pos) =>
      if headerRoot == rootId then
        if hrootId : rootId < Q.roots.size then
          if hroot : Q.roots.getD rootId 0 < Q.E.n then
            let data := pre.extract pos pre.size
            match hpre : prepass1 Q.M Q.W (groupArrays Q.G) Q.out data Q.keys
                (Q.roots.getD rootId 0) fuel with
            | none => none
            | some st => some (st.cuts.reverse.attach.map fun snap =>
                ⟨rootId, hrootId, hroot, snap.val,
                  ⟨data, fuel, st, hpre, by simpa using snap.property⟩⟩)
          else none
        else none
      else none
  else none

/-- Canonical sibling exclusions, represented in increasing column order. -/
def cutExcluded (Q : Prepared) (cut : Cut Q) : List Nat :=
  let root := Q.roots.getD cut.rootId 0
  (List.range Q.E.n).filter fun c =>
    c != root && decide (Q.keys.getD root 0 ≤ Q.keys.getD c 0) &&
      !cut.snap.chosen.contains c && cut.snap.avail.get! c != 1

/-- Bind a complete V3B1 header to a canonical cut. The chosen vector is in
 root-first order; excluded order may differ, but its set is exact. -/
def taskStart (Q : Prepared) (cut : Cut Q) (data : ByteArray) : Option Nat :=
  if data.size < 2 ^ 31 && 10 ≤ data.size &&
      data.get! 0 == 86 && data.get! 1 == 51 &&
      data.get! 2 == 66 && data.get! 3 == 49 && readU16 data 4 == cut.rootId then
    let chosenCount := readU16 data 6
    let chosenBase := 8
    let afterChosen := chosenBase + 2 * chosenCount
    if afterChosen + 2 ≤ data.size then
      let excludedCount := readU16 data afterChosen
      let excludedBase := afterChosen + 2
      let stop := excludedBase + 2 * excludedCount
      if stop < data.size then
        let chosen := readIds data 2 chosenBase chosenCount
        let excluded := readIds data 2 excludedBase excludedCount
        if decide chosen.Nodup && chosen.all (fun c => decide (c < Q.E.n)) &&
            chosen == cut.snap.chosen.reverse &&
            decide excluded.Nodup && excluded.all (fun c => decide (c < Q.E.n)) &&
            excluded.mergeSort (· ≤ ·) == cutExcluded Q cut then some stop
        else none
      else none
    else none
  else none

/-- Public counted task checker: header binding, canonical state, native node
 traversal, successful status and exact body consumption are all mandatory. -/
def checkTaskCountNat (Q : Prepared) (cut : Cut Q) (data : ByteArray) (fuel : Nat) : Option Nat :=
  if fuel < 2 ^ 31 then
    match taskStart Q cut data with
    | none => none
    | some pos =>
      let initial := setPos pos (initState Q.M Q.P cut.snap)
      let result := node Q.M Q.P data
        (leaf Q.M Q.P Q.W (groupArrays Q.G) Q.out data) fuel cut.snap.chosen.length initial
      if result.ok && result.pos == data.size then some result.nodes else none
  else none

/-- Fully guarded packed attempt. The original task header is mandatory here
 too, so this helper cannot accept an arbitrary caller-supplied offset. -/
def checkTaskCountFast (Q : Prepared) (cut : Cut Q) (data : ByteArray)
    (fuel : Nat) : Option Nat :=
  if hsize : fuel < 2 ^ 31 ∧ data.size < 2 ^ 31 then
    if Q.P.maxTouch ≤ 32 ∧ Q.M.m ≤ 192 ∧ Q.M.k ≤ 64 ∧ Q.M.n < 2 ^ 31 ∧
        cut.snap.logm < 2 ^ 64 ∧ cut.snap.chosen.length ≤ Q.M.n + 1 ∧
        CDCert.TwoLevel.ExecP6.syndOKAux cut.snap.synd Q.M.m cut.snap.odd = true then
      match Q.fastPre with
      | none => none
      | some packed =>
        match taskStart Q cut data with
        | none => none
        | some pos =>
          let initial := Fast32.setPos pos.toUInt32
            (Fast32.initState Q.M Q.P cut.snap (Q.M.n + 1))
          let result := Fast32.nodeDirect packed.val data Q.W (groupArrays Q.G) Q.out hsize.2
            fuel cut.snap.chosen.length initial
          if result.ok && result.pos.toNat == data.size then some result.nodes.toNat else none
    else none
  else none

/-- The sole public CLI acceptance route. A failed packed attempt retries the
 original canonical task through the exact arbitrary-width Nat engine. -/
def checkTaskCount (Q : Prepared) (cut : Cut Q) (data : ByteArray) (fuel : Nat) : Option Nat :=
  match checkTaskCountFast Q cut data fuel with
  | some count => some count
  | none => checkTaskCountNat Q cut data fuel

/-- The Boolean checker is exactly the successful-result projection. -/
def checkTask (Q : Prepared) (cut : Cut Q) (data : ByteArray) (fuel : Nat) : Bool :=
  (checkTaskCount Q cut data fuel).isSome

end CDCert.V3.Native
