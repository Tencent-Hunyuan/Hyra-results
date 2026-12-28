/- `ffdist code-fast` (`Code-Fast`): IO front end (TRUSTED GLUE, like TL2Main.lean) of the Lean-checked stabilizer
code distance. All accept/reject decisions are made by the frozen executable core `Code/ExecQ.lean` and its
machine-checked proved refinements (`Code/ExecQFast.lean`, `Code/ExecQSetupV2Core.lean`, `Code/ExecQP6.lean`,
`Code/ExecQSetupV3Core.lean`), proved in `lean_proofs/Code/{FastQMain,FastQSetup,FastQSetupV2,FastQP6Main,
FastQSetupV3}.lean` against frozen `Code/ExecSpec.lean` (Q9 non-CSS, Q10 CSS):
 - `buildMatBits` + `I.wf` (`FastQSetupV3.colOK_buildMatBits`: `colOK I (buildMatBits I) = I.wf`)
 - `buildSideBits` + `I.wf` (`FastQSetupV3.sideOK_buildSideBits`: `sideOK I b (buildSideBits I b) = I.wf`)
 - `ExecQF.basisOKF` (`FastQSetup.stmt_fastSetupQ`: `basisOKF = basisOK`)
 - `ExecQSetupV3Core.groupQOKF3` (`FastQSetupV3.groupQOKF3_sound`: `groupQOKF3 -> frozen groupQOK`)
 - `ExecQSetupV3Core.mkPreQ6WrapShared` + `ExecQP6.taskQ6Checked` (`FastQSetupV3.stmt_fastTaskQP6CheckedShared`:
 `isSome = true -> frozen task1q = true`, zero extra free hypotheses beyond `E.WF`).

 ffdist code-fast --plan INST CERT ORDER SYMW MODE W basisOKF (+ cssOK for X/Z), matrix check, groupQOKF3
 ffdist code-fast --l1s INST ORDER SYMW MODE W ROOTPOS PREPASS A B
 the prepass of root ROOTPOS from the file PREPASS (one frozen file per root); stdin carries
 frames (u64 little-endian length, bytes): tasks A..B-1 of its verified cuts, then end of stream
 ffdist code-fast --l1sm INST ORDER SYMW MODE W FROM TO PREDIR
 ffdist code-fast --witness INST CERT PAULI basisOKF and witnessOK; prints the Pauli weight
 MODE = full (3n columns, qubit groups) | X | Z (one-sided CSS matrices, injective groups)
 Exit 0 = VERIFIED, 2 = REJECTED, 3 = INFRA (a stream ended early / was misaligned; nothing is verified). -/
import Code.ExecQ
import Code.ExecQFast
import Code.ExecQSetupV2Core
import Code.ExecQP6
import Code.ExecQSetupV3Core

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

/-- Certificate file (untrusted data, fully checked by basisOKF = basisOK): u rows, U masks, v rows, al, be, Y. -/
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

/-- Mode → (search matrix, its proved check, group table).
 By `FastQSetupV3.colOK_buildMatBits`, `colOK I (buildMatBits I) = I.wf`;
 by `FastQSetupV3.sideOK_buildSideBits`, `sideOK I b (buildSideBits I b) = I.wf`. -/
def modeMat (I : Inst) (mode : String) : Option (Cols × Bool × Array Nat × Array (List Nat)) :=
  if mode == "full" then
    let E := Code.ExecQSetupV3Core.buildMatBits I
    some (E, I.wf, grp3A E.n, mem3A E.n)
  else if mode == "X" || mode == "Z" then
    let b := mode == "Z"
    let E := Code.ExecQSetupV3Core.buildSideBits I b
    some (E, I.wf && cssOK I, grpIdA E.n, memIdA E.n)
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
    if !Code.ExecQF.basisOKF I B then return ← fail "basis rejected"
    if !matok then return ← fail "matrix rejected"
    if !Code.ExecQSetupV3Core.groupQOKF3 E keys roots G grp mem then return ← fail "group rejected"
    return ← out s!"\{\"status\":\"PLAN_VERIFIED\",\"mode\":\"{a[5]!}\",\"n\":{I.n},\"gens\":{I.gens.size},\"logicals\":{I.logs.size},\"columns\":{E.n},\"roots\":{roots.size},\"group\":{G.length},\"W\":{W},\"ms\":{(← IO.monoMsNow) - t0}}"
  else if mode == "--l1s" && a.size == 10 then
    let I ← match ← rdInst a[1]! with | .ok I => pure I | .error e => return ← fail e
    let some W := a[5]!.toNat? | return ← fail "W"
    let some (E, matok, grp, mem) := modeMat I a[4]! | return ← fail "mode"
    let (keys, roots) ← match parseOrder (← IO.FS.readFile a[2]!) E.n with | .ok x => pure x | .error e => return ← fail e
    let G ← match parseWitness (← IO.FS.readFile a[3]!) E.n E.m E.k with | .ok G => pure G | .error e => return ← fail e
    if !matok then return ← fail "matrix rejected"
    if !Code.ExecQSetupV3Core.groupQOKF3 E keys roots G grp mem then return ← fail "group rejected"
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
    let some st := prepass1q M W ga [] pre grp mem keys (roots.getD pos 0) (fuelOf W) | return ← fail "prepass rejected"
    let cuts := st.cuts.reverse.toArray
    let preQ6 := Code.ExecQSetupV3Core.mkPreQ6WrapShared M grp mem
    let mut tnodes : Nat := 0
    for j in [A:min Bk cuts.size] do
      let fb ← match ← readFrame h with
        | .ok (some b) => pure b
        | .ok none => return ← infra s!"stream ended before task {j}"
        | .error e => return ← infra s!"task {j}: {e}"
      if hdrFields fb != some (pos :: (cuts[j]!).chosen.mergeSort (· ≤ ·)) then
        return ← infra s!"task {j} header does not match cut {j}"
      let some td := strip fb | return ← fail s!"task {j} header"
      let some tn := Code.ExecQP6.taskQ6Checked M preQ6 W ga [] td grp mem (cuts[j]!) (fuelOf W) | return ← fail s!"task {j} rejected"
      tnodes := tnodes + tn
    match ← readFrame h with
    | .ok none => pure ()
    | .ok (some _) => return ← infra "frames left after the last task"
    | .error e => return ← infra s!"after the last task: {e}"
    return ← out s!"\{\"status\":\"L1_VERIFIED\",\"mode\":\"{a[4]!}\",\"root_position\":{pos},\"cuts\":{cuts.size},\"from\":{A},\"to\":{min Bk cuts.size},\"prepass_nodes\":{st.nodes},\"task_nodes\":{tnodes},\"W\":{W},\"ms\":{(← IO.monoMsNow) - t0}}"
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
    if !Code.ExecQSetupV3Core.groupQOKF3 E keys roots G grp mem then return ← fail "group rejected"
    let some P0 := a[6]!.toNat? | return ← fail "FROM"
    let some P1 := a[7]!.toNat? | return ← fail "TO"
    if P1 > roots.size || P0 > P1 then return ← fail "root range"
    let M := ofCols E
    let ga := (G.map (·.g)).toArray
    let h ← IO.getStdin
    let preQ6 := Code.ExecQSetupV3Core.mkPreQ6WrapShared M grp mem
    let mut tot := 0
    let mut tnodes : Nat := 0
    for pos in [P0:P1] do
      let pb ← IO.FS.readBinFile s!"{a[8]!}/l1_pre_root{pad3 pos}.bin"
      if hdrFields pb != some [pos] then return ← infra s!"prepass header is not root {pos}"
      let some pre := strip pb | return ← fail s!"prepass header {pos}"
      let some st := prepass1q M W ga [] pre grp mem keys (roots.getD pos 0) (fuelOf W) | return ← fail s!"prepass {pos} rejected"
      let cuts := st.cuts.reverse.toArray
      for j in [0:cuts.size] do
        let fb ← match ← readFrame h with
          | .ok (some b) => pure b
          | .ok none => return ← infra s!"stream ended before root {pos} task {j}"
          | .error e => return ← infra s!"root {pos} task {j}: {e}"
        if hdrFields fb != some (pos :: (cuts[j]!).chosen.mergeSort (· ≤ ·)) then
          return ← infra s!"root {pos} task {j} header does not match cut {j}"
        let some td := strip fb | return ← fail s!"root {pos} task {j} header"
        let some tn := Code.ExecQP6.taskQ6Checked M preQ6 W ga [] td grp mem (cuts[j]!) (fuelOf W) | return ← fail s!"root {pos} task {j} rejected"
        tnodes := tnodes + tn
      tot := tot + 1
      IO.println s!"\{\"status\":\"ROOT_VERIFIED\",\"root_position\":{pos},\"cuts\":{cuts.size},\"prepass_nodes\":{st.nodes}}"
    match ← readFrame h with
    | .ok none => pure ()
    | .ok (some _) => return ← infra "frames left after the last root"
    | .error e => return ← infra s!"after the last root: {e}"
    return ← out s!"\{\"status\":\"L1_VERIFIED\",\"mode\":\"{a[4]!}\",\"multi\":true,\"from\":{P0},\"to\":{P1},\"roots\":{tot},\"W\":{W},\"task_nodes\":{tnodes},\"ms\":{(← IO.monoMsNow) - t0}}"
  else if mode == "--witness" && a.size == 4 then
    let I ← match ← rdInst a[1]! with | .ok I => pure I | .error e => return ← fail e
    let B ← match parseCert (← IO.FS.readFile a[2]!) I.n with | .ok B => pure B | .error e => return ← fail e
    let ptoks := tokens (← IO.FS.readFile a[3]!)
    let (P, j) ← match parseRow ptoks I.n 0 with | .ok x => pure x | .error e => return ← fail e
    if j != ptoks.size then return ← fail "extra pauli tokens"
    if !Code.ExecQF.basisOKF I B then return ← fail "basis rejected"
    if !witnessOK I P then return ← fail "witness rejected"
    return ← out s!"\{\"status\":\"WITNESS_VERIFIED\",\"weight\":{pwtB I.n P},\"ms\":{(← IO.monoMsNow) - t0}}"
  else return ← fail "mode"
