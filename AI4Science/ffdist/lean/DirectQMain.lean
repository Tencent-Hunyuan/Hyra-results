/- `ffdist direct-q` (`Direct-Q`): IO front end (TRUSTED GLUE) of the Lean-checked single-level circuit
distance checker with quotient-leaf pruning. All accept/reject decisions are made by the proved executable
cores: `decide R.WF` (`CDCert/Core.lean`), `groupQOK` with identity groups `grpIdA` / `memIdA` (`Code/ExecQ.lean`),
`prepass1qq` / `task1qq` (`Code/ExecQQ.lean`) or the `TL1S` streaming machine (`Code/ExecQS.lean`), and
`transferOK` (`CDCert/CoreAll.lean`). These match the hypotheses of `Stmt_execCircuitQ` and (with `--full`)
`Stmt_execCircuitQFull` in `Circ/CircSpecQ.lean` (proved in `Circ/CircQ1.lean`), with empty Level-1 candidate
list and `fuel = W + 4`.
Trusted here: the matrix parser (`parseMatrix`: it defines the claim), the pairing of each call with its bytes
(prepass file per root position, task frames in verified-cut order), the stream IO loop, and the combiner rule
(a verdict is complete only for `FROM = 0` and `TO = R`, where `R` is read from `ORDER`).

 ffdist direct-q --plan R.matrix ORDER SYMW W [--full F.matrix TRANSFER]
 ffdist direct-q --unit R.matrix ORDER SYMW W FROM TO PREDIR [--full F.matrix TRANSFER]
 plan checks + roots FROM..TO-1 in ONE process on the same parsed inputs; prepass files
 PREDIR/l1_pre_rootIII.bin; stdin carries all tasks of those roots' verified cuts (TL1B frames or TL1S)
 Exit 0 = VERIFIED, 2 = REJECTED, 3 = INFRA (a stream ended early / was misaligned; nothing is verified). -/
import Code.ExecQQ
import Code.ExecQS

open CDCert CDCert.TwoLevel.Exec CDCert.Fast CDCert.Code.Exec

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

/-- Matrix file (TL2Main.lean `parseMatrix`, verbatim; identical to CDStream.lean, circuit form). -/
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

/-- Symmetry witnesses (TL2Main.lean `parseWitness`, unchanged). -/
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

/-- Transfer file (TL2Main.lean `parseTransfer`, verbatim). -/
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

/-- Strip a trace header: L1 prepass "TL1P" root; L1 task "TL1B" root chosen sibex (TL2Main.lean). -/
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
  else none
  return b.extract p b.size

def hdrFields (b : ByteArray) : Option (List Nat) := do
  if b.size < 4 then none
  let mg := String.fromUTF8! (b.extract 0 4)
  if mg == "TL1P" then
    let (r, _) ← rdv b 4; return [r]
  else if mg == "TL1B" then
    let (r, p) ← rdv b 4; let (ch, _) ← rdList b p; return r :: ch.mergeSort (· ≤ ·)
  else none

def fuelOf (W : Nat) : Nat := W + 4

def pad3 (x : Nat) : String := String.ofList (List.replicate (3 - (toString x).length) '0' ++ (toString x).toList)

def readExact (h : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut acc := ByteArray.emptyWithCapacity n
  while acc.size < n do
    let chunk ← h.read (USize.ofNat (min (n - acc.size) 16777216))
    if chunk.isEmpty then break
    acc := acc ++ chunk
  return acc

def readFrame (h : IO.FS.Stream) : IO (Except String (Option ByteArray)) := do
  let hd ← readExact h 8
  if hd.size == 0 then return .ok none
  if hd.size < 8 then return .error "truncated frame header"
  let n := (List.range 8).foldl (fun acc i => acc + (hd.get! i).toNat * 256 ^ i) 0
  if n > 2 ^ 36 then return .error "frame too large"
  let b ← readExact h n
  if b.size < n then return .error "truncated frame"
  return .ok (some b)

/-! ### Task-frame sources . A stream of task frames is either
* TL1B: frames `u64 little-endian length, bytes` (bytes = 'TL1B' header + records), the frozen `readFrame` format, or
* TL1S: frames `'TL1S' rdv root, rdList chosen, rdList (unused), records` with NO length: the records of a task are fed
 to the streaming machine `feedS` (Code/ExecQS.lean) chunk by chunk and the task ends where the machine's parse of the
 root node ends (QS1: the frozen `task1qq` accepts exactly those bytes). The next frame starts right after it.
The format is fixed by the first 4 bytes of the stream; a frame of the other format later in the stream is INFRA. -/

structure Src where
  h : IO.FS.Stream
  pend : ByteArray
  eof : Bool
  chunk : Nat
  fmt : Nat -- 0 = not yet known, 1 = TL1B, 2 = TL1S

def Src.fill (s : Src) : IO Src := do
  if s.eof then return s
  let c ← s.h.read (USize.ofNat s.chunk)
  if c.isEmpty then return { s with eof := true } else return { s with pend := s.pend ++ c }

partial def Src.ensure (s : Src) (k : Nat) : IO Src := do
  if s.pend.size ≥ k || s.eof then return s else Src.ensure (← s.fill) k

def isTL1S (b : ByteArray) : Bool :=
  b.size ≥ 4 && b.get! 0 == 84 && b.get! 1 == 76 && b.get! 2 == 49 && b.get! 3 == 83

def Src.detect (s : Src) : IO Src := do
  if s.fmt != 0 then return s
  let s ← s.ensure 4
  return { s with fmt := if isTL1S s.pend then 2 else 1 }

/-- End of the task frames: no byte left. -/
def Src.atEnd (s : Src) : IO (Bool × Src) := do
  let s ← s.ensure 1
  return (s.pend.size == 0 && s.eof, s)

/-- TL1B: one u64-length frame (the frozen `readFrame` semantics, read through the buffer). -/
def Src.frameB (s : Src) : IO (Except String (Option ByteArray) × Src) := do
  let s ← s.ensure 8
  if s.pend.size == 0 then return (.ok none, s)
  if s.pend.size < 8 then return (.error "truncated frame header", s)
  let n := (List.range 8).foldl (fun acc i => acc + (s.pend.get! i).toNat * 256 ^ i) 0
  if n > 2 ^ 36 then return (.error "frame too large", s)
  let s ← s.ensure (8 + n)
  if s.pend.size < 8 + n then return (.error "truncated frame", s)
  return (.ok (some (s.pend.extract 8 (8 + n))), { s with pend := s.pend.extract (8 + n) s.pend.size })

/-- TL1S header: the fields (root :: sorted chosen, as `hdrFields`) and its length. -/
def hdrS (b : ByteArray) : Option (List Nat × Nat) := do
  if !isTL1S b then none
  let (r, p) ← rdv b 4
  let (ch, p) ← rdList b p
  let (_, p) ← rdList b p
  return (r :: ch.mergeSort (· ≤ ·), p)

/-- W1: the largest unfinished record a TL1S window may hold beyond one chunk (64 MiB). -/
def windowCap : Nat := 67108864

inductive TaskRes where
  | ok
  | reject (why : String)
  | infra (why : String)

/-- One task of the stream: the frame for cut `cut` with expected header fields `want`. -/
partial def Src.taskQ (s : Src) (M : Mx) (inc : ByteArray) (W : Nat) (ga : Array (Array Nat)) (grp : Array Nat)
    (mem : Array (List Nat)) (P : QPre) (want : List Nat) (cut : Snap) (tag : String) : IO (TaskRes × Src) := do
  let s ← s.detect
  if s.fmt == 1 then
    let (r, s) ← s.frameB
    let fb ← match r with
      | .ok (some b) => pure b
      | .ok none => return (.infra s!"stream ended before {tag}", s)
      | .error e => return (.infra s!"{tag}: {e}", s)
    if isTL1S fb then return (.infra s!"{tag}: TL1S frame in a TL1B stream", s)
    if hdrFields fb != some want then return (.infra s!"{tag} header does not match its cut", s)
    let some td := strip fb | return (.reject s!"{tag} header", s)
    if !task1qq M W ga [] td grp mem cut (fuelOf W) then return (.reject s!"{tag} rejected", s)
    return (.ok, s)
  else
    -- the TL1S header: read until it parses (it is small; more than 1 MiB without a header is INFRA)
    let rec hdr (s : Src) : IO (Option (List Nat × Nat) × Src) := do
      match hdrS s.pend with
      | some x => return (some x, s)
      | none =>
        if s.pend.size ≥ 4 && !isTL1S s.pend then return (none, s)
        if s.eof || s.pend.size > 1048576 then return (none, s)
        hdr (← s.fill)
    let s ← s.ensure 1
    if s.pend.size == 0 && s.eof then return (.infra s!"stream ended before {tag}", s)
    let (hx, s) ← hdr s
    let some (fields, hl) := hx | return (.infra s!"{tag}: no TL1S header", s)
    if fields != want then return (.infra s!"{tag} header does not match its cut", s)
    let mut c := feedS M inc W ga [] false grp mem P (initS M cut (fuelOf W)) (s.pend.extract hl s.pend.size)
    let mut s := { s with pend := ByteArray.empty }
    -- W1: after `trimS` a running window holds only the unfinished record and at most one chunk; a record that no
    -- further bytes can complete (over-long varint, huge count) would otherwise buffer the rest of the stream: INFRA.
    while c.status == .running && !s.eof do
      if c.buf.size > s.chunk + windowCap then return (.infra s!"{tag}: record exceeds the window cap", s)
      let ch ← s.h.read (USize.ofNat s.chunk)
      if ch.isEmpty then s := { s with eof := true } else c := feedS M inc W ga [] false grp mem P c ch
    if c.status == .running && c.buf.size > s.chunk + windowCap then
      return (.infra s!"{tag}: record exceeds the window cap", s)
    match c.status with
    | .accepted => return (.ok, { s with pend := leftoverS c })
    | .rejected => return (.reject s!"{tag} rejected", s)
    | .stuck => return (.infra s!"{tag}: step budget exhausted", s)
    | .running => return (.infra s!"stream ended inside {tag}", s)

/-- The chunk size of TL1S reads (bytes): env CODECHECK_CHUNK (tests), default 32 MiB. -/
def chunkSize : IO Nat := do
  match (← IO.getEnv "CODECHECK_CHUNK") with
  | some v => match v.toNat? with | some n => return max n 1 | none => return 33554432
  | none => return 33554432

/-- The circuit front end. One parse of R / ORDER / SYMW (and F / TRANSFER with `--full`) serves the plan checks and
every root of the unit, so all calls of one verdict are on the same inputs (as ffdist code-fast `--unit`, D1-D4). -/
def main (args : List String) : IO UInt32 := do
  let a := args.toArray
  let out (s : String) : IO UInt32 := do IO.println s; return 0
  let fail (s : String) : IO UInt32 := do IO.eprintln s!"REJECT {s}"; IO.println "{\"status\":\"REJECTED\"}"; return 2
  let infra (s : String) : IO UInt32 := do
    IO.eprintln s!"INFRA {s}"; IO.println s!"\{\"status\":\"INFRA\",\"why\":\"{s}\"}"; return 3
  if a.size < 1 then return ← fail "usage"
  let mode := a[0]!
  let base := if mode == "--plan" then 5 else if mode == "--unit" then 8 else 0
  if base == 0 then return ← fail "usage"
  let full := a.size == base + 3 && a[base]! == "--full"
  if !(a.size == base || full) then return ← fail "usage"
  let t0 ← IO.monoMsNow
  -- a missing / unreadable file is INFRA (nothing is verified), not an uncaught exception
  let rdT (path : String) : IO (Option String) := do try pure (some (← IO.FS.readFile path)) catch _ => pure none
  let rdB (path : String) : IO (Option ByteArray) := do try pure (some (← IO.FS.readBinFile path)) catch _ => pure none
  let some txtR ← rdT a[1]! | return ← infra "cannot read R"
  let R ← match parseMatrix txtR with | .ok R => pure R | .error e => return ← fail e
  let some txtORDER ← rdT a[2]! | return ← infra "cannot read ORDER"
  let (keys, roots) ← match parseOrder txtORDER R.n with | .ok x => pure x | .error e => return ← fail e
  let some txtSYMW ← rdT a[3]! | return ← infra "cannot read SYMW"
  let G ← match parseWitness txtSYMW R.n R.m R.k with | .ok G => pure G | .error e => return ← fail e
  let some W := a[4]!.toNat? | return ← fail "W"
  let grp := grpIdA R.n
  let mem := memIdA R.n
  -- CQ1 / CQ2 plan hypotheses
  if !(decide R.WF) then return ← fail "matrix not well formed"
  if !groupQOK R keys roots G grp mem then return ← fail "group rejected"
  let mut fcols := 0
  if full then
    let some txtF ← rdT a[base + 1]! | return ← infra "cannot read F"
    let F ← match parseMatrix txtF with | .ok F => pure F | .error e => return ← fail e
    let some txtTRANSFER ← rdT a[base + 2]! | return ← infra "cannot read TRANSFER"
    let (kappa, P, A, N) ← match parseTransfer txtTRANSFER F.n R.m F.k with
      | .ok x => pure x | .error e => return ← fail e
    if !transferOK F R kappa P A N then return ← fail "transfer rejected"
    fcols := F.n
  let shape := s!"\"rows\":{R.m},\"logicals\":{R.k},\"columns\":{R.n},\"roots\":{roots.size},\"group\":{G.length},\"W\":{W},\"full\":{full},\"full_columns\":{fcols}"
  if mode == "--plan" then
    return ← out s!"\{\"status\":\"PLAN_VERIFIED\",{shape},\"ms\":{(← IO.monoMsNow) - t0}}"
  -- --unit: roots FROM..TO-1 (CQ1 / CQ2 search hypotheses), list = [], fuel = W + 4
  let some P0 := a[5]!.toNat? | return ← fail "FROM"
  let some P1 := a[6]!.toNat? | return ← fail "TO"
  if P1 > roots.size || P0 > P1 then return ← fail "root range"
  let M := ofCols R
  let ga := (G.map (·.g)).toArray
  let h ← IO.getStdin
  let inc := incOf M
  let P := mkQPre M
  let mut src : Src := ⟨h, ByteArray.empty, false, ← chunkSize, 0⟩
  let mut tot := 0
  let mut ncuts := 0
  let mut pnodes := 0
  for pos in [P0:P1] do
    let some pb ← rdB s!"{a[7]!}/l1_pre_root{pad3 pos}.bin" | return ← infra s!"cannot read the prepass file of root {pos}"
    if hdrFields pb != some [pos] then return ← infra s!"prepass header is not root {pos}"
    let some pre := strip pb | return ← fail s!"prepass header {pos}"
    let some st := prepass1qq M W ga [] pre grp mem keys (roots.getD pos 0) (fuelOf W) | return ← fail s!"prepass {pos} rejected"
    let cuts := st.cuts.reverse.toArray
    for j in [0:cuts.size] do
      let (r, s') ← src.taskQ M inc W ga grp mem P (pos :: (cuts[j]!).chosen.mergeSort (· ≤ ·)) (cuts[j]!) s!"root {pos} task {j}"
      src := s'
      match r with
      | .ok => pure ()
      | .reject why => return ← fail why
      | .infra why => return ← infra why
    tot := tot + 1
    ncuts := ncuts + cuts.size
    pnodes := pnodes + st.nodes
  let (e, _) ← src.atEnd
  if !e then return ← infra "frames left after the last root"
  let ms := (← IO.monoMsNow) - t0
  if P0 == 0 && P1 == roots.size then
    let claim := if full then "F.toMat.DistGt W (CQ2): circuit distance of the full DEM >= W+1"
      else "R.toMat.DistGt W (CQ1): circuit distance of R >= W+1"
    return ← out s!"\{\"status\":\"CIRCUIT_LOWER_BOUND_VERIFIED\",\"claim\":\"{claim}\",{shape},\"checked_roots\":{tot},\"cuts\":{ncuts},\"prepass_nodes\":{pnodes},\"ms\":{ms}}"
  return ← out s!"\{\"status\":\"UNIT_VERIFIED\",\"note\":\"partial: roots {P0}..{P1 - 1} of {roots.size}; NOT a distance claim\",{shape},\"from\":{P0},\"to\":{P1},\"checked_roots\":{tot},\"cuts\":{ncuts},\"prepass_nodes\":{pnodes},\"ms\":{ms}}"
