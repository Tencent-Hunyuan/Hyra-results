/- `ffdist pl-fast` (`PL-Fast`): IO front end (TRUSTED GLUE) of the two-level project-and-lift checker.
All accept/reject decisions are made by the proved executable core `TwoLevel/ExecCore.lean` (`planOK`, `prepass1`,
`l2OK`, `transferOK`) and, for Level-1 tasks, by its bitmask P6 refinement `TwoLevel/ExecFastCore.lean` and
`TwoLevel/ExecFastP6.lean` (proved in `TwoLevel/FastMainF.lean` and `TwoLevel/FastP6Main.lean` against
`TwoLevel/ExecSpec.lean`). Trusted here: the parsers of the R and full matrices (they define the claim), the
pairing of each call with its bytes, and the combiner that requires every call to succeed on one common set of
plan inputs.

 ffdist pl-fast --plan COMMON [--full FULL TRANSFER]
 ffdist pl-fast --l1 COMMON ROOTPOS PREPASS TASKDIR A B (prepass of root ROOTPOS; tasks A..B-1 of its cuts)
 ffdist pl-fast --l2 COMMON L2DIR A B (pairs (l, w) with index l*|G| + w in A..B-1)
 ffdist pl-fast --l1s COMMON ROOTPOS PREPASS A B stream form of --l1: the prepass of root ROOTPOS is read from the
 file PREPASS (one frozen file per root, so every unit of a root checks its tasks against the cuts of
 the SAME prepass); stdin carries frames (u64 little-endian length, bytes): tasks A..B-1 of the
 verified cuts, then end of stream
 ffdist pl-fast --l2s COMMON A B stream form of --l2: stdin carries the L2 blocks of pairs A..B-1, in order
 Exit 0 = VERIFIED, 2 = REJECTED (a record was refused), 3 = INFRA (the stream ended early, a frame was truncated,
 or frames were left over: no record was refused; nothing is verified).
 COMMON = R.matrix E.matrix E.order E.witness cmap span list W
 Trace files: L1 prepass "TL1P" + root, tasks "TL1B" + header, L2 "TL2A" + yi + y; the header is skipped (untrusted:
 the core takes the task state from the verified prepass, the L2 y from the list and the symmetry). -/
import TwoLevel.ExecCore
import TwoLevel.ExecFastCore
import TwoLevel.ExecFastP6
import Std.Data.HashMap

open CDCert CDCert.TwoLevel.Exec CDCert.Fast

instance : Inhabited Snap := ⟨⟨ByteArray.empty, ByteArray.empty, 0, 0, []⟩⟩
instance : Inhabited SymW := ⟨⟨#[], #[], #[], #[], #[], #[]⟩⟩

def isDigits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit
def tokens (s : String) : Array String :=
  (((s.map (fun c => if c.isWhitespace then ' ' else c)).splitOn " ").filter (fun t => !t.isEmpty)).toArray
def need (b : Bool) (why : String) : Except String Unit := if b then .ok () else .error why
def natTok (toks : Array String) (i : Nat) (why : String) : Except String Nat := do
  let some t := toks[i]? | .error why
  need (isDigits t) why
  return t.toNat!

/-- Matrix file (identical to CDStream.lean `parseMatrix`, circuit form). -/
def parseMatrix (s : String) : Except String Cols := do
  let toks := tokens s
  let rows ← natTok toks 0 "matrix/header"
  let logs ← natTok toks 1 "matrix/header"
  let n ← natTok toks 2 "matrix/header"
  need (rows < 65536 && logs ≤ 64) "matrix/header"
  let mut i := 3
  let mut supp : Array (List Nat) := #[]
  let mut lab : Array (List Nat) := #[]
  for _ in [0:n] do
    let mask ← natTok toks i "column"
    let deg ← natTok toks (i + 1) "column"
    need (deg ≤ rows) "column"
    need (logs == 64 || mask < 2 ^ logs) "logical mask width"
    let mut ds : List Nat := []
    for j in [0:deg] do
      let d ← natTok toks (i + 2 + j) "detector"
      need (d < rows) "detector"
      need (!ds.contains d) "duplicate detector"
      ds := ds ++ [d]
    supp := supp.push ds
    lab := lab.push ((List.range logs).filter (fun j => mask.testBit j))
    i := i + 2 + deg
  need (i == toks.size) "extra matrix tokens"
  return ⟨rows, logs, n, supp, lab⟩

def parseOrder (s : String) (n : Nat) : Except String (Array Nat × Array Nat) := do
  let toks := tokens s
  let n2 ← natTok toks 0 "order header"
  let nr ← natTok toks 1 "order header"
  need (n2 == n && toks.size == 2 + n + nr) "order header"
  let keys ← (List.range n).toArray.mapM (fun c => natTok toks (2 + c) "orbit key")
  let roots ← (List.range nr).toArray.mapM (fun i => natTok toks (2 + n + i) "root list")
  return (keys, roots)

def parseWitness (s : String) (n m k : Nat) : Except String (List SymW) := do
  let toks := tokens s
  let cnt ← natTok toks 0 "witness count"
  let mut i := 1
  let mut out : Array SymW := #[]
  for _ in [0:cnt] do
    let rd := fun (len : Nat) (i : Nat) => (List.range len).toArray.mapM (fun j => natTok toks (i + j) "witness")
    let g ← rd n i; i := i + n
    let gi ← rd n i; i := i + n
    let p ← rd m i; i := i + m
    let pinv ← rd m i; i := i + m
    let mut A : Array (List Nat) := #[]
    for _ in [0:k] do
      let len ← natTok toks i "witness row"; let r ← rd len (i + 1); A := A.push r.toList; i := i + 1 + len
    let mut N : Array (List Nat) := #[]
    for _ in [0:k] do
      let len ← natTok toks i "witness row"; let r ← rd len (i + 1); N := N.push r.toList; i := i + 1 + len
    out := out.push ⟨g, gi, p, pinv, A, N⟩
  need (i == toks.size) "extra witness tokens"
  return out.toList

/-- cmap file: n, then n entries (-1 = no class -> E.n). -/
def parseCmap (s : String) (n ne : Nat) : Except String (Array Nat) := do
  let toks := tokens (s.replace "-1" (toString ne))
  let n2 ← natTok toks 0 "cmap header"
  need (n2 == n && toks.size == n + 1) "cmap size"
  (List.range n).toArray.mapM (fun c => natTok toks (c + 1) "cmap")

/-- span file: rows, then per row: length, entries. -/
def parseRows (s : String) : Except String (Array (List Nat)) := do
  let toks := tokens s
  let rows ← natTok toks 0 "rows header"
  let mut i := 1
  let mut out : Array (List Nat) := #[]
  for _ in [0:rows] do
    let len ← natTok toks i "row"
    let r ← (List.range len).mapM (fun j => natTok toks (i + 1 + j) "row")
    out := out.push r; i := i + 1 + len
  need (i == toks.size) "extra row tokens"
  return out

/-- skeleton list: entries "len c1 .. clen". -/
def parseList (s : String) : Except String (List (List Nat)) := do
  let toks := tokens s
  let mut i := 0
  let mut out : Array (List Nat) := #[]
  while i < toks.size do
    let len ← natTok toks i "list"
    let r ← (List.range len).mapM (fun j => natTok toks (i + 1 + j) "list")
    out := out.push (r.mergeSort (· ≤ ·)); i := i + 1 + len
  return out.toList

def parseTransfer (s : String) (fn rm fk : Nat) : Except String (Array Nat × Array (List Nat) × Array (List Nat) × Array (List Nat)) := do
  let toks := tokens s
  let kappa ← (List.range fn).toArray.mapM (fun c => natTok toks c "kappa")
  let mut i := fn
  let rd := fun (len : Nat) (i : Nat) => (List.range len).toArray.mapM (fun j => natTok toks (i + j) "transfer")
  let mut P : Array (List Nat) := #[]
  for _ in [0:rm] do
    let len ← natTok toks i "transfer row"; let r ← rd len (i + 1); P := P.push r.toList; i := i + 1 + len
  let mut A : Array (List Nat) := #[]
  for _ in [0:fk] do
    let len ← natTok toks i "transfer row"; let r ← rd len (i + 1); A := A.push r.toList; i := i + 1 + len
  let mut N : Array (List Nat) := #[]
  for _ in [0:fk] do
    let len ← natTok toks i "transfer row"; let r ← rd len (i + 1); N := N.push r.toList; i := i + 1 + len
  need (i == toks.size) "extra transfer tokens"
  return (kappa, P, A, N)

structure Common where
  R : Cols
  E : Cols
  keys : Array Nat
  roots : Array Nat
  G : List SymW
  cmap : Array Nat
  span : Array (List Nat)
  list : List (List Nat)
  W : Nat
  byCls : Array (List Nat)

def loadCommon (a : Array String) (i : Nat) : IO (Except String Common) := do
  let rd (j : Nat) : IO String := IO.FS.readFile a[i + j]!
  let go : ExceptT String IO Common := do
    let R ← liftExcept (parseMatrix (← rd 0))
    let E ← liftExcept (parseMatrix (← rd 1))
    let (keys, roots) ← liftExcept (parseOrder (← rd 2) E.n)
    let G ← liftExcept (parseWitness (← rd 3) E.n E.m E.k)
    let cmap ← liftExcept (parseCmap (← rd 4) R.n E.n)
    let span ← liftExcept (parseRows (← rd 5))
    let list ← liftExcept (parseList (← rd 6))
    let some W := (a[i + 7]!).toNat? | throw "W"
    -- byCls (untrusted: checked by byClsOK inside planOK)
    let mut byCls : Array (List Nat) := Array.replicate E.n []
    for c in (List.range R.n).reverse do
      let k := cmap.getD c E.n
      if k < E.n then byCls := byCls.modify k (c :: ·)
    return ⟨R, E, keys, roots, G, cmap, span, list, W, byCls⟩
  go.run
where liftExcept {α} (e : Except String α) : ExceptT String IO α := ExceptT.mk (pure e)

/-- Strip a trace header: L1 prepass "TL1P" root; L1 task "TL1B" root chosen sibex; L2 "TL2A" yi y. -/
def strip (b : ByteArray) : Option ByteArray := do
  if b.size < 4 then none
  let mg := String.fromUTF8! (b.extract 0 4)
  let mut p := 4
  if mg == "TL1P" then
    let (_, q) ← rdv b p; p := q
  else if mg == "TL1B" then
    let (_, q) ← rdv b p; p := q
    let (_, q) ← rdList b p; p := q
    let (_, q) ← rdList b p; p := q
  else if mg == "TL2A" then
    let (_, q) ← rdv b p; p := q
    let (_, q) ← rdList b p; p := q
  else none
  return b.extract p b.size

/-- Header fields of a stream frame (untrusted). Used only to tell a misaligned stream (INFRA: nothing verified) from
a refused record: TL1P → [root]; TL1B → root :: sorted chosen; TL2A → index :: sorted y. -/
def hdrFields (b : ByteArray) : Option (List Nat) := do
  if b.size < 4 then none
  let mg := String.fromUTF8! (b.extract 0 4)
  if mg == "TL1P" then
    let (r, _) ← rdv b 4; return [r]
  else if mg == "TL1B" then
    let (r, p) ← rdv b 4; let (ch, _) ← rdList b p; return r :: ch.mergeSort (· ≤ ·)
  else if mg == "TL2A" then
    let (yi, p) ← rdv b 4; let (y, _) ← rdList b p; return yi :: y.mergeSort (· ≤ ·)
  else none

def fuelOf (W : Nat) : Nat := W + 4

/-- Read exactly n bytes (fewer only at the end of the stream). -/
def readExact (h : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut acc := ByteArray.emptyWithCapacity n
  while acc.size < n do
    let chunk ← h.read (USize.ofNat (min (n - acc.size) 16777216))
    if chunk.isEmpty then break
    acc := acc ++ chunk
  return acc

/-- The next frame (u64 little-endian length, then the bytes); `none` at a clean end of the stream. -/
def readFrame (h : IO.FS.Stream) : IO (Except String (Option ByteArray)) := do
  let hd ← readExact h 8
  if hd.size == 0 then return .ok none
  if hd.size < 8 then return .error "truncated frame header"
  let n := (List.range 8).foldl (fun acc i => acc + (hd.get! i).toNat * 256 ^ i) 0
  if n > 2 ^ 36 then return .error "frame too large"
  let b ← readExact h n
  if b.size < n then return .error "truncated frame"
  return .ok (some b)

def pad (k x : Nat) : String := String.ofList (List.replicate (k - (toString x).length) '0' ++ (toString x).toList)

def main (args : List String) : IO UInt32 := do
  let a := args.toArray
  let out (s : String) : IO UInt32 := do IO.println s; return 0
  let fail (s : String) : IO UInt32 := do IO.eprintln s!"REJECT {s}"; IO.println "{\"status\":\"REJECTED\"}"; return 2
  let infra (s : String) : IO UInt32 := do
    IO.eprintln s!"INFRA {s}"; IO.println s!"\{\"status\":\"INFRA\",\"why\":\"{s}\"}"; return 3
  if a.size < 9 then return ← fail "usage"
  let mode := a[0]!
  let c ← match ← loadCommon a 1 with | .ok c => pure c | .error e => return ← fail e
  let t0 ← IO.monoMsNow
  let M := ofCols c.E
  let ga := (c.G.map (·.g)).toArray
  -- fast task check (TwoLevel/ExecFastCore.lean; ExecFastSpec `Stmt_fastTask`): tables of M, built once
  let fpre := TwoLevel.ExecP6.mkPreWrap M
  if mode == "--plan" then
    if !planOK c.R c.E c.cmap c.span c.byCls c.keys c.roots c.G c.list then return ← fail "plan rejected"
    if a.size ≥ 12 && a[9]! == "--full" then
      let F ← match parseMatrix (← IO.FS.readFile a[10]!) with | .ok F => pure F | .error e => return ← fail e
      let (kappa, P, A, N) ← match parseTransfer (← IO.FS.readFile a[11]!) F.n c.R.m F.k with
        | .ok x => pure x | .error e => return ← fail e
      if !transferOK F c.R kappa P A N then return ← fail "transfer rejected"
    return ← out s!"\{\"status\":\"PLAN_VERIFIED\",\"roots\":{c.roots.size},\"group\":{c.G.length},\"list\":{c.list.length},\"ms\":{(← IO.monoMsNow) - t0}}"
  else if mode == "--l1" && a.size == 14 then
    let some pos := a[9]!.toNat? | return ← fail "rootpos"
    let some A := a[12]!.toNat? | return ← fail "A"
    let some B := a[13]!.toNat? | return ← fail "B"
    if pos ≥ c.roots.size then return ← fail "rootpos"
    let some pre := strip (← IO.FS.readBinFile a[10]!) | return ← fail "prepass header"
    let some st := prepass1 M c.W ga c.list pre c.keys (c.roots.getD pos 0) (fuelOf c.W) | return ← fail "prepass rejected"
    let cuts := st.cuts.reverse.toArray
    let mut nodes := st.nodes
    for j in [A:min B cuts.size] do
      let fn := s!"{a[11]!}/l1_r{pad 3 pos}_t{pad 6 j}.bin"
      let some td := strip (← IO.FS.readBinFile fn) | return ← fail s!"task {j} header"
      let some _ := TwoLevel.ExecP6.taskP6Checked M fpre c.W ga c.list td (cuts[j]!) (fuelOf c.W) | return ← fail s!"task {j} rejected"
    return ← out s!"\{\"status\":\"L1_VERIFIED\",\"root_position\":{pos},\"cuts\":{cuts.size},\"from\":{A},\"to\":{min B cuts.size},\"prepass_nodes\":{nodes},\"ms\":{(← IO.monoMsNow) - t0}}"
  else if mode == "--l2" && a.size == 12 then
    let some A := a[10]!.toNat? | return ← fail "A"
    let some B := a[11]!.toNat? | return ← fail "B"
    -- map y -> file (untrusted pairing: a wrong file is rejected by l2OK)
    let es ← System.FilePath.readDir a[9]!
    let mut byY : Std.HashMap (List Nat) String := {}
    for e in es do
      if e.fileName.startsWith "l2_" then
        let b ← IO.FS.readBinFile e.path.toString
        if b.size ≥ 4 then
          match rdv b 4 with
          | some (_, p) => match rdList b p with
            | some (y, _) => byY := byY.insert (y.mergeSort (· ≤ ·)) e.path.toString
            | none => pure ()
          | none => pure ()
    let Gs := c.G.toArray
    let L := c.list.toArray
    let total := L.size * Gs.size
    for idx in [A:min B total] do
      let l := L[idx / Gs.size]!
      let w := Gs[idx % Gs.size]!
      let y := imageSorted w.g l
      let some f := byY.get? y | return ← fail s!"no L2 block for pair {idx}"
      let some d := strip (← IO.FS.readBinFile f) | return ← fail s!"L2 header {idx}"
      if !l2OK (ofCols c.R) c.cmap c.byCls c.E.n y c.W d (fuelOf c.W) then return ← fail s!"L2 pair {idx} rejected"
    return ← out s!"\{\"status\":\"L2_VERIFIED\",\"pairs\":{total},\"from\":{A},\"to\":{min B total},\"ms\":{(← IO.monoMsNow) - t0}}"
  else if mode == "--l1s" && a.size == 13 then
    let some pos := a[9]!.toNat? | return ← fail "rootpos"
    let some A := a[11]!.toNat? | return ← fail "A"
    let some B := a[12]!.toNat? | return ← fail "B"
    if pos ≥ c.roots.size then return ← fail "rootpos"
    let h ← IO.getStdin
    let pb ← IO.FS.readBinFile a[10]!
    if hdrFields pb != some [pos] then return ← infra "prepass header is not this root"
    let some pre := strip pb | return ← fail "prepass header"
    let some st := prepass1 M c.W ga c.list pre c.keys (c.roots.getD pos 0) (fuelOf c.W) | return ← fail "prepass rejected"
    let cuts := st.cuts.reverse.toArray
    let mut tnodes : Nat := 0
    for j in [A:min B cuts.size] do
      let fb ← match ← readFrame h with
        | .ok (some b) => pure b
        | .ok none => return ← infra s!"stream ended before task {j}"
        | .error e => return ← infra s!"task {j}: {e}"
      if hdrFields fb != some (pos :: (cuts[j]!).chosen.mergeSort (· ≤ ·)) then
        return ← infra s!"task {j} header does not match cut {j}"
      let some td := strip fb | return ← fail s!"task {j} header"
      let some tn := TwoLevel.ExecP6.taskP6Checked M fpre c.W ga c.list td (cuts[j]!) (fuelOf c.W) | return ← fail s!"task {j} rejected"
      tnodes := tnodes + tn
    match ← readFrame h with
    | .ok none => pure ()
    | .ok (some _) => return ← infra "frames left after the last task"
    | .error e => return ← infra s!"after the last task: {e}"
    return ← out s!"\{\"status\":\"L1_VERIFIED\",\"mode\":\"stream\",\"root_position\":{pos},\"cuts\":{cuts.size},\"from\":{A},\"to\":{min B cuts.size},\"prepass_nodes\":{st.nodes},\"task_nodes\":{tnodes},\"ms\":{(← IO.monoMsNow) - t0}}"
  else if mode == "--l2s" && a.size == 11 then
    let some A := a[9]!.toNat? | return ← fail "A"
    let some B := a[10]!.toNat? | return ← fail "B"
    let h ← IO.getStdin
    let Gs := c.G.toArray
    let L := c.list.toArray
    let total := L.size * Gs.size
    for idx in [A:min B total] do
      let l := L[idx / Gs.size]!
      let w := Gs[idx % Gs.size]!
      let y := imageSorted w.g l
      let fb ← match ← readFrame h with
        | .ok (some b) => pure b
        | .ok none => return ← infra s!"stream ended before pair {idx}"
        | .error e => return ← infra s!"pair {idx}: {e}"
      if hdrFields fb != some (idx :: y) then return ← infra s!"pair {idx} header does not match its y"
      let some d := strip fb | return ← fail s!"L2 header {idx}"
      if !l2OK (ofCols c.R) c.cmap c.byCls c.E.n y c.W d (fuelOf c.W) then return ← fail s!"L2 pair {idx} rejected"
    match ← readFrame h with
    | .ok none => pure ()
    | .ok (some _) => return ← infra "frames left after the last pair"
    | .error e => return ← infra s!"after the last pair: {e}"
    return ← out s!"\{\"status\":\"L2_VERIFIED\",\"mode\":\"stream\",\"pairs\":{total},\"from\":{A},\"to\":{min B total},\"ms\":{(← IO.monoMsNow) - t0}}"
  else return ← fail "mode"
