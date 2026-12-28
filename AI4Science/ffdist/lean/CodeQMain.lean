/- `ffdist code-q` (`Code-Q`): IO front end (TRUSTED GLUE) of the Lean-checked stabilizer code distance
with quotient-leaf pruning (`Code/ExecQQ.lean`, proved in `Code/ExecComposeQQ.lean` against `Code/ExecSpecQ.lean`)
and `TL1S` streamed task frames (`Code/ExecQS.lean`, proved in `Code/ExecQSProof.lean` against `Code/ExecQSSpec.lean`).
All accept/reject decisions are made by the proved executable core (`basisOK`, `colOK`, `sideOK`, `cssOK`, `groupQOK`,
`prepass1qq`, `task1qq`, `witnessOK`). Trusted here: the instance parser (it defines the claim: n, the generators S
and the claimed logicals Lg), the pairing of each call with its bytes, and the combiner that requires every unit to
pass on one common set of inputs at one W.

 ffdist code-q --plan INST CERT ORDER SYMW MODE W basisOK (+ cssOK for X/Z), the matrix check, groupQOK
 ffdist code-q --l1s INST ORDER SYMW MODE W ROOTPOS PREPASS A B
 the prepass of root ROOTPOS from the file PREPASS (one frozen file per root); stdin carries
 frames (u64 little-endian length, bytes): tasks A..B-1 of its verified cuts, then end of stream
 ffdist code-q --l1sm INST ORDER SYMW MODE W FROM TO PREDIR
 ffdist code-q --witness INST CERT PAULI basisOK and witnessOK; prints the Pauli weight
 ffdist code-q --unit INST CERT ORDER SYMW MODE W FROM TO PREDIR plan checks + roots FROM..TO-1 in one
 process on the same inputs; FROM = 0, TO = R (R read from ORDER) gives the complete verdict
 MODE = full (3n columns, qubit groups) | X | Z (one-sided CSS matrices, injective groups)
 Exit 0 = VERIFIED, 2 = REJECTED, 3 = INFRA (a stream ended early / was misaligned; nothing is verified).

Instance file format: optional legacy header line `stabcert-bnb-instance 1`;
`n m nl`; m generator rows and nl logical rows `r q_0 l_0 .. q_{r-1} l_{r-1}` (labels 1 = X, 2 = Z, 3 = Y, strictly
ascending qubits). The remaining sections (orbit indices, representatives, domain) are untrusted search hints
and are NOT part of the instance semantics here; they are read only to check the token grammar. -/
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

/-- One operator row at token i: `r q_0 l_0 ...`; returns the bitmask Pauli and the next token index. -/
def parseRow (toks : Array String) (n i : Nat) : Except String (PB × Nat) := do
  let r ← natTok toks i "row length"
  need (r ≤ n) "row length"
  let mut x := 0
  let mut z := 0
  let mut last : Option Nat := none
  for j in [0:r] do
    let q ← natTok toks (i + 1 + 2 * j) "row qubit"
    let l ← natTok toks (i + 2 + 2 * j) "row label"
    need (q < n) "qubit range"
    need (1 ≤ l && l ≤ 3) "label range"
    need (match last with | some p => p < q | none => true) "qubits not strictly ascending"
    last := some q
    if l == 1 || l == 3 then x := x ||| 2 ^ q
    if l == 2 || l == 3 then z := z ||| 2 ^ q
  return (⟨x, z⟩, i + 1 + 2 * r)

/-- The instance (trusted: it defines the claim). -/
def parseInst (s : String) : Except String Inst := do
  let toks0 := tokens s
  let toks := if toks0.size ≥ 2 && toks0[0]! == "stabcert-bnb-instance" then toks0.extract 2 toks0.size else toks0
  if toks0.size ≥ 2 && toks0[0]! == "stabcert-bnb-instance" then need (toks0[1]! == "1") "instance version"
  let n ← natTok toks 0 "instance header"
  let m ← natTok toks 1 "instance header"
  let nl ← natTok toks 2 "instance header"
  let mut i := 3
  let mut gens : Array PB := #[]
  for _ in [0:m] do
    let (P, j) ← parseRow toks n i
    gens := gens.push P; i := j
  let mut logs : Array PB := #[]
  for _ in [0:nl] do
    let (P, j) ← parseRow toks n i
    logs := logs.push P; i := j
  -- search hints (not semantics): n orbit indices, the representatives, optional domain token
  for k in [0:n] do let _ ← natTok toks (i + k) "orbit index"
  i := i + n
  let no ← natTok toks i "representatives"
  for k in [0:no] do let _ ← natTok toks (i + 1 + k) "representative"
  i := i + 1 + no
  if i < toks.size then
    need (toks[i]! == "P" || toks[i]! == "X" || toks[i]! == "Z") "domain"
    i := i + 1
  need (i == toks.size) "extra instance tokens"
  return ⟨n, gens, logs⟩

/-- A list of bitmask rows: count, then per row `r q l ...` over n qubits. -/
def parseRows (toks : Array String) (n i0 : Nat) : Except String (Array PB × Nat) := do
  let cnt ← natTok toks i0 "rows count"
  let mut i := i0 + 1
  let mut out : Array PB := #[]
  for _ in [0:cnt] do
    let (P, j) ← parseRow toks n i
    out := out.push P; i := j
  return (out, i)

/-- A list of bitmasks given as index lists: count, then per entry `len i_1 .. i_len`. -/
def parseMasks (toks : Array String) (i0 : Nat) : Except String (Array Nat × Nat) := do
  let cnt ← natTok toks i0 "masks count"
  let mut i := i0 + 1
  let mut out : Array Nat := #[]
  for _ in [0:cnt] do
    let len ← natTok toks i "mask length"
    let mut v := 0
    for j in [0:len] do
      let b ← natTok toks (i + 1 + j) "mask bit"
      v := v ||| 2 ^ b
    out := out.push v; i := i + 1 + len
  return (out, i)

/-- Certificate file (untrusted data, fully checked by basisOK): u rows, U masks, v rows, al masks, be masks, Y masks. -/
def parseCert (s : String) (n : Nat) : Except String CertB := do
  let toks := tokens s
  let (u, i) ← parseRows toks n 0
  let (U, i) ← parseMasks toks i
  let (v, i) ← parseRows toks n i
  let (al, i) ← parseMasks toks i
  let (be, i) ← parseMasks toks i
  let (Y, i) ← parseMasks toks i
  need (i == toks.size) "extra cert tokens"
  return ⟨u, U, v, al, be, Y⟩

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

/-- The search matrix built from the instance (trusted construction; checked again by colOK / sideOK). -/
def buildMat (I : Inst) (ncol : Nat) (col : Nat → PB) : Cols :=
  let m := I.gens.size
  let l := I.logs.size
  ⟨m, l, ncol,
   (List.range ncol).toArray.map (fun c => (List.range m).filter (fun a => symB (col c) (I.gens.getD a pb0))),
   (List.range ncol).toArray.map (fun c => (List.range l).filter (fun j => symB (col c) (I.logs.getD j pb0)))⟩

/-- Mode → (search matrix, its check, group table). -/
def modeMat (I : Inst) (mode : String) : Option (Cols × Bool × Array Nat × Array (List Nat)) :=
  if mode == "full" then
    let E := buildMat I (3 * I.n) colB
    some (E, colOK I E, grp3A E.n, mem3A E.n)
  else if mode == "X" || mode == "Z" then
    let b := mode == "Z"
    let E := buildMat I I.n (fun q => unitB I.n (if b then q + I.n else q))
    some (E, sideOK I b E && cssOK I, grpIdA E.n, memIdA E.n)
  else none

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

/-- Pauli weight (verbatim the definition of Code/ExecSpec.lean `pwtB`; Q5: pwtB = pwt). -/
def pwtB (n : Nat) (P : PB) : Nat := ((List.range n).filter (fun i => P.x.testBit i || P.z.testBit i)).length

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

def main (args : List String) : IO UInt32 := do
  let a := args.toArray
  let out (s : String) : IO UInt32 := do IO.println s; return 0
  let fail (s : String) : IO UInt32 := do IO.eprintln s!"REJECT {s}"; IO.println "{\"status\":\"REJECTED\"}"; return 2
  let infra (s : String) : IO UInt32 := do
    IO.eprintln s!"INFRA {s}"; IO.println s!"\{\"status\":\"INFRA\",\"why\":\"{s}\"}"; return 3
  if a.size < 1 then return ← fail "usage"
  let mode := a[0]!
  let t0 ← IO.monoMsNow
  let rdInst (p : String) : IO (Except String Inst) := do return parseInst (← IO.FS.readFile p)
  if mode == "--plan" && a.size == 7 then
    let I ← match ← rdInst a[1]! with | .ok I => pure I | .error e => return ← fail e
    let B ← match parseCert (← IO.FS.readFile a[2]!) I.n with | .ok B => pure B | .error e => return ← fail e
    let some W := a[6]!.toNat? | return ← fail "W"
    let some (E, matok, grp, mem) := modeMat I a[5]! | return ← fail "mode"
    let (keys, roots) ← match parseOrder (← IO.FS.readFile a[3]!) E.n with | .ok x => pure x | .error e => return ← fail e
    let G ← match parseWitness (← IO.FS.readFile a[4]!) E.n E.m E.k with | .ok G => pure G | .error e => return ← fail e
    if !basisOK I B then return ← fail "basis rejected"
    if !matok then return ← fail "matrix rejected"
    if !groupQOK E keys roots G grp mem then return ← fail "group rejected"
    return ← out s!"\{\"status\":\"PLAN_VERIFIED\",\"mode\":\"{a[5]!}\",\"n\":{I.n},\"gens\":{I.gens.size},\"logicals\":{I.logs.size},\"columns\":{E.n},\"roots\":{roots.size},\"group\":{G.length},\"W\":{W},\"ms\":{(← IO.monoMsNow) - t0}}"
  else if mode == "--l1s" && a.size == 10 then
    let I ← match ← rdInst a[1]! with | .ok I => pure I | .error e => return ← fail e
    let some W := a[5]!.toNat? | return ← fail "W"
    let some (E, matok, grp, mem) := modeMat I a[4]! | return ← fail "mode"
    let (keys, roots) ← match parseOrder (← IO.FS.readFile a[2]!) E.n with | .ok x => pure x | .error e => return ← fail e
    let G ← match parseWitness (← IO.FS.readFile a[3]!) E.n E.m E.k with | .ok G => pure G | .error e => return ← fail e
    if !matok then return ← fail "matrix rejected"
    if !groupQOK E keys roots G grp mem then return ← fail "group rejected"
    let some pos := a[6]!.toNat? | return ← fail "rootpos"
    let some A := a[8]!.toNat? | return ← fail "A"
    let some Bk := a[9]!.toNat? | return ← fail "B"
    if pos ≥ roots.size then return ← fail "rootpos"
    let M := ofCols E
    let ga := (G.map (·.g)).toArray
    let h ← IO.getStdin
    let pb ← IO.FS.readBinFile a[7]!
    if hdrFields pb != some [pos] then return ← infra "prepass header is not this root"
    let some pre := strip pb | return ← fail "prepass header"
    let some st := prepass1qq M W ga [] pre grp mem keys (roots.getD pos 0) (fuelOf W) | return ← fail "prepass rejected"
    let cuts := st.cuts.reverse.toArray
    let inc := incOf M
    let P := mkQPre M
    let mut src : Src := ⟨h, ByteArray.empty, false, ← chunkSize, 0⟩
    for j in [A:min Bk cuts.size] do
      let (r, s') ← src.taskQ M inc W ga grp mem P (pos :: (cuts[j]!).chosen.mergeSort (· ≤ ·)) (cuts[j]!) s!"task {j}"
      src := s'
      match r with
      | .ok => pure ()
      | .reject why => return ← fail why
      | .infra why => return ← infra why
    let (e, _) ← src.atEnd
    if !e then return ← infra "frames left after the last task"
    return ← out s!"\{\"status\":\"L1_VERIFIED\",\"mode\":\"{a[4]!}\",\"root_position\":{pos},\"cuts\":{cuts.size},\"from\":{A},\"to\":{min Bk cuts.size},\"prepass_nodes\":{st.nodes},\"W\":{W},\"ms\":{(← IO.monoMsNow) - t0}}"
  else if mode == "--l1sm" && a.size == 9 then
    -- several roots in one process (saves the per-process instance / matrix / group checks): roots FROM..TO-1, each
    -- with its frozen prepass PREDIR/l1_pre_rootIII.bin; stdin carries, root after root, ALL tasks of each root's
    -- verified cuts (frames), then end of stream. One verdict line per root, then a summary line.
    let I ← match ← rdInst a[1]! with | .ok I => pure I | .error e => return ← fail e
    let some W := a[5]!.toNat? | return ← fail "W"
    let some (E, matok, grp, mem) := modeMat I a[4]! | return ← fail "mode"
    let (keys, roots) ← match parseOrder (← IO.FS.readFile a[2]!) E.n with | .ok x => pure x | .error e => return ← fail e
    let G ← match parseWitness (← IO.FS.readFile a[3]!) E.n E.m E.k with | .ok G => pure G | .error e => return ← fail e
    if !matok then return ← fail "matrix rejected"
    if !groupQOK E keys roots G grp mem then return ← fail "group rejected"
    let some P0 := a[6]!.toNat? | return ← fail "FROM"
    let some P1 := a[7]!.toNat? | return ← fail "TO"
    if P1 > roots.size || P0 > P1 then return ← fail "root range"
    let M := ofCols E
    let ga := (G.map (·.g)).toArray
    let h ← IO.getStdin
    let inc := incOf M
    let P := mkQPre M
    let mut src : Src := ⟨h, ByteArray.empty, false, ← chunkSize, 0⟩
    let mut tot := 0
    for pos in [P0:P1] do
      let pb ← IO.FS.readBinFile s!"{a[8]!}/l1_pre_root{pad3 pos}.bin"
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
      IO.println s!"\{\"status\":\"ROOT_VERIFIED\",\"root_position\":{pos},\"cuts\":{cuts.size},\"prepass_nodes\":{st.nodes}}"
    let (e, _) ← src.atEnd
    if !e then return ← infra "frames left after the last root"
    return ← out s!"\{\"status\":\"L1_VERIFIED\",\"mode\":\"{a[4]!}\",\"multi\":true,\"from\":{P0},\"to\":{P1},\"roots\":{tot},\"W\":{W},\"ms\":{(← IO.monoMsNow) - t0}}"
  else if mode == "--unit" && a.size == 10 then
    -- (Code-Q single-process unit mode; D1-D4 bound INSIDE the front end): ONE process does the plan checks AND the
    -- L1 roots FROM..TO-1 on the SAME parsed inputs: basisOK (D3: no separate plan run to bind), the matrix check
    -- (sideOK includes cssOK for X/Z), groupQOK; the root count R is taken from the order file itself and printed (D1);
    -- prepass files are PREDIR/l1_pre_rootIII.bin, named here (D4); the verdict KIND is PAULI only for mode full, SIDE
    -- for X/Z (D2). With FROM = 0 and TO = R the line is a complete verdict for the run (no combiner needed).
    -- ffdist code-fast --unit INST CERT ORDER SYMW MODE W FROM TO PREDIR
    let I ← match ← rdInst a[1]! with | .ok I => pure I | .error e => return ← fail e
    let B ← match parseCert (← IO.FS.readFile a[2]!) I.n with | .ok B => pure B | .error e => return ← fail e
    let some W := a[6]!.toNat? | return ← fail "W"
    let some (E, matok, grp, mem) := modeMat I a[5]! | return ← fail "mode"
    let (keys, roots) ← match parseOrder (← IO.FS.readFile a[3]!) E.n with | .ok x => pure x | .error e => return ← fail e
    let G ← match parseWitness (← IO.FS.readFile a[4]!) E.n E.m E.k with | .ok G => pure G | .error e => return ← fail e
    if !basisOK I B then return ← fail "basis rejected"
    if !matok then return ← fail "matrix rejected"
    if !groupQOK E keys roots G grp mem then return ← fail "group rejected"
    let some P0 := a[7]!.toNat? | return ← fail "FROM"
    let some P1 := a[8]!.toNat? | return ← fail "TO"
    if P1 > roots.size || P0 > P1 then return ← fail "root range"
    let M := ofCols E
    let ga := (G.map (·.g)).toArray
    let h ← IO.getStdin
    let inc := incOf M
    let P := mkQPre M
    let mut src : Src := ⟨h, ByteArray.empty, false, ← chunkSize, 0⟩
    let mut tot := 0
    for pos in [P0:P1] do
      let pb ← IO.FS.readBinFile s!"{a[9]!}/l1_pre_root{pad3 pos}.bin"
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
      IO.println s!"\{\"status\":\"ROOT_VERIFIED\",\"root_position\":{pos},\"cuts\":{cuts.size},\"prepass_nodes\":{st.nodes}}"
    let (e, _) ← src.atEnd
    if !e then return ← infra "frames left after the last root"
    let kind := if a[5]! == "full" then "PAULI" else "SIDE"
    IO.println s!"\{\"status\":\"UNIT_VERIFIED\",\"kind\":\"{kind}\",\"mode\":\"{a[5]!}\",\"roots_total\":{roots.size},\"from\":{P0},\"to\":{P1},\"roots\":{tot},\"W\":{W},\"inst\":\"{a[1]!}\",\"cert\":\"{a[2]!}\",\"order\":\"{a[3]!}\",\"symw\":\"{a[4]!}\",\"predir\":\"{a[9]!}\",\"ms\":{(← IO.monoMsNow) - t0}}"
    if P0 == 0 && P1 == roots.size then
      if a[5]! == "full" then
        return ← out s!"\{\"status\":\"CODE_LOWER_BOUND_VERIFIED\",\"why\":\"Pauli distance >= {W + 1}\",\"inst\":\"{a[1]!}\",\"W\":{W}}"
      else
        return ← out s!"\{\"status\":\"SIDE_VERIFIED\",\"why\":\"one CSS side ({a[5]!}): column distance >= {W + 1}; NOT a Pauli-distance claim\",\"inst\":\"{a[1]!}\",\"W\":{W}}"
    return 0
  else if mode == "--witness" && a.size == 4 then
    let I ← match ← rdInst a[1]! with | .ok I => pure I | .error e => return ← fail e
    let B ← match parseCert (← IO.FS.readFile a[2]!) I.n with | .ok B => pure B | .error e => return ← fail e
    let ptoks := tokens (← IO.FS.readFile a[3]!)
    let (P, j) ← match parseRow ptoks I.n 0 with | .ok x => pure x | .error e => return ← fail e
    if j != ptoks.size then return ← fail "extra pauli tokens"
    if !basisOK I B then return ← fail "basis rejected"
    if !witnessOK I P then return ← fail "witness rejected"
    return ← out s!"\{\"status\":\"WITNESS_VERIFIED\",\"weight\":{pwtB I.n P},\"ms\":{(← IO.monoMsNow) - t0}}"
  else return ← fail "mode"
