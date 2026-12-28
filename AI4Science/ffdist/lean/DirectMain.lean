/- `ffdist direct`: streaming whole-certificate front end of the Lean-verified checker (direct circuit and classical LDPC modes).
 Reads one decompressed chunk at a time.

 ffdist direct MATRIX CAP ORDER WITNESS CLAIM_TOKEN [--full FULL TRANSFER | --puncture FULL PUNCTURE] --list LISTFILE [--block A B | --plan-only] [--classical]

 LISTFILE: one decompressed chunk path per line, line i = root position i. Default: plan (+transfer/puncture) and every root.
 Soundness (proved in CDCert/StreamProof.lean and CDCert/PunctProof.lean): checkPlan ∧ ∀ i, fastChunkFull i ⇒ DistGt (or CodeDistGt).
 Trusted here: the parsing of MATRIX into `Cols` (it defines the claim), the IO loop, and the Lean compiler/runtime.
 The ORDER and WITNESS parsers are NOT trusted: whatever they return is checked by the proved core. -/
import CDCert.StreamCore
import CDCert.PunctCore

open CDCert

def isDigits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

def tokens (s : String) : Array String :=
  (((s.map (fun c => if c.isWhitespace then ' ' else c)).splitOn " ").filter (fun t => !t.isEmpty)).toArray

def need (b : Bool) (why : String) : Except String Unit := if b then .ok () else .error why

def natTok (toks : Array String) (i : Nat) (why : String) : Except String Nat := do
  let some t := toks[i]? | .error why
  need (isDigits t) why
  return t.toNat!

/-- Matrix file (direct/stream format). -/
def parseMatrix (s : String) (classical : Bool) : Except String Cols := do
  let toks := tokens s
  let rows ← natTok toks 0 "matrix/header"
  let logs ← natTok toks 1 "matrix/header"
  let n ← natTok toks 2 "matrix/header"
  need (rows < 65536 && logs ≤ 64) "matrix/header"
  if classical then need (logs == 0) "classical matrix must carry zero logical masks"
  let mut i := 3
  let mut supp : Array (List Nat) := #[]
  let mut lab : Array (List Nat) := #[]
  for _ in [0:n] do
    let mask ← natTok toks i "column"
    let deg ← natTok toks (i + 1) "column"
    need (deg ≤ rows) "column"
    need (logs == 64 || mask < 2 ^ logs) "logical mask width"
    if classical then need (mask == 0) "classical matrix must carry zero logical masks"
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

/-- Order file: `n nr`, n keys, nr roots (untrusted: checkAll checks what it needs). -/
def parseOrder (s : String) (n : Nat) : Except String (Array Nat × Array Nat) := do
  let toks := tokens s
  let n2 ← natTok toks 0 "order header"
  let nr ← natTok toks 1 "order header"
  need (n2 == n && toks.size == 2 + n + nr) "order header"
  let keys ← (List.range n).toArray.mapM (fun c => natTok toks (2 + c) "orbit key")
  let roots ← (List.range nr).toArray.mapM (fun i => natTok toks (2 + n + i) "root list")
  return (keys, roots)

/-- Witness file: count, then per element g (n), gi (n), p (m), pinv (m), k rows of A, k rows of N
(each row: length then indices). Untrusted. -/
def parseWitness (s : String) (n m k : Nat) : Except String (List SymW) := do
  let toks := tokens s
  let cnt ← natTok toks 0 "witness count"
  let mut i := 1
  let mut out : List SymW := []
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
    out := out ++ [⟨g, gi, p, pinv, A, N⟩]
  need (i == toks.size) "extra witness tokens"
  return out

/-- Transfer witness: kappa (F.n), P rows (R.m), A rows (F.k), N rows (F.k). Untrusted. -/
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

def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none

/-- Puncture witness: u (Hp.n entries), then Hp.m rows of N (length + entries). Untrusted. -/
def parsePunct (s : String) (np mp : Nat) : Except String (Array Nat × Array (List Nat)) := do
  let toks := tokens s
  let u ← (List.range np).toArray.mapM (fun c => natTok toks c "u")
  let mut i := np
  let mut N : Array (List Nat) := #[]
  for _ in [0:mp] do
    let len ← natTok toks i "N row"
    let r ← (List.range len).toArray.mapM (fun j => natTok toks (i + 1 + j) "N")
    N := N.push r.toList; i := i + 1 + len
  need (i == toks.size) "extra puncture tokens"
  return (u, N)

def argVal (args : List String) (flag : String) : Option String :=
  match args.dropWhile (· != flag) with
  | _ :: v :: _ => some v
  | _ => none

def run (args : List String) : IO (Except String String) := do
  let classical := args.contains "--classical"
  if classical && args.contains "--full" then return .error "--full is for circuit claims (S10 is circuit-only)"
  let some cap := (if isDigits args[1]! then some args[1]!.toNat! else none) | return .error "cap"
  unless 1 ≤ cap && cap < 255 do return .error "cap"
  let tokS := args[4]!.toList
  unless tokS.length == 64 do return .error "token"
  let some token := (List.range 32).mapM (fun i => do
      let a ← hexVal tokS[2*i]!; let b ← hexVal tokS[2*i+1]!; pure (16 * a + b)) | return .error "token"
  let C ← match parseMatrix (← IO.FS.readFile args[0]!) classical with
    | .ok C => pure C | .error e => return .error e
  let (keys, roots) ← match parseOrder (← IO.FS.readFile args[2]!) C.n with
    | .ok x => pure x | .error e => return .error e
  let G ← match parseWitness (← IO.FS.readFile args[3]!) C.n C.m C.k with
    | .ok x => pure x | .error e => return .error e
  let some listf := argVal args "--list" | return .error "--list required"
  let files := ((← IO.FS.readFile listf).splitOn "\n").filter (· ≠ "") |>.toArray
  unless files.size == roots.size do return .error "chunk list length differs from the root list"
  let planOnly := args.contains "--plan-only"
  let blockArgs := (args.dropWhile (· != "--block")).drop 1
  let (a, b) ← if args.contains "--block" then
      match blockArgs with
      | x :: y :: _ =>
        if isDigits x && isDigits y && x.toNat! ≤ y.toNat! && y.toNat! ≤ roots.size then pure (x.toNat!, y.toNat!)
        else return .error "--block needs A B with A <= B <= number of roots"
      | _ => return .error "--block needs A B"
    else pure (0, roots.size)
  let block := args.contains "--block"
  let start ← IO.monoMsNow
  -- plan (and transfer): checked unless this is a pure block run
  if !block then
    if let some ff := argVal args "--full" then
      let some tf := argVal (args.dropWhile (· != "--full") |>.drop 1) ff | return .error "--full needs two files"
      let F ← match parseMatrix (← IO.FS.readFile ff) false with
        | .ok F => pure F | .error e => return .error ("full matrix: " ++ e)
      let (kappa, P, A, N) ← match parseTransfer (← IO.FS.readFile tf) F.n C.m F.k with
        | .ok x => pure x | .error e => return .error e
      unless transferOK F C kappa P A N do return .error "transfer rejected"
    if let some hf := argVal args "--puncture" then
      unless classical do return .error "--puncture is for classical claims"
      let some pf := argVal (args.dropWhile (· != "--puncture") |>.drop 1) hf | return .error "--puncture needs two files"
      let Hf ← match parseMatrix (← IO.FS.readFile hf) true with
        | .ok F => pure F | .error e => return .error ("full code matrix: " ++ e)
      let (u, N) ← match parsePunct (← IO.FS.readFile pf) C.n C.m with
        | .ok x => pure x | .error e => return .error e
      unless punctOK Hf C u N do return .error "puncture witness rejected"
      -- trusted glue : u DEFINES which punctured code is claimed. Only standard LEFT puncturing is accepted:
      -- the first Hf.n - Hp.n coordinates are removed and the rest kept in order (5G: blocks 0,1 of Z columns each).
      unless (List.range C.n).all (fun c => u.getD c 0 == c + (Hf.n - C.n)) do
        return .error "puncture map is not the standard left puncturing"
    unless Fast.checkPlan C classical keys roots G do return .error "plan rejected (WF / symmetry / cover)"
    if planOnly then return .ok "{\"status\":\"PLAN_VERIFIED\"}"
  let M := Fast.ofCols C
  let mut nodes := 0
  for i in [a:b] do
    let data ← IO.FS.readBinFile files[i]!
    unless Fast.fastChunkFull M classical cap keys roots.size token i (roots.getD i 0) data do
      return .error s!"root position {i} rejected"
    nodes := nodes + (readLE data (data.size - 8) 8).getD 0
  let secs := (Float.ofNat ((← IO.monoMsNow) - start)) / 1000.0
  if block then
    return .ok s!"\{\"status\":\"BLOCK_VERIFIED\",\"from\":{a},\"to\":{b},\"nodes\":{nodes},\"seconds\":{secs}}"
  return .ok s!"\{\"status\":\"FULL_LOWER_BOUND_VERIFIED\",\"scope\":\"{if (argVal args "--full").isSome then "full DEM matrix" else if (argVal args "--puncture").isSome then "punctured code (every nonzero punctured codeword of the full code)" else "matrix"}\",\"distance_at_least\":{cap + 1},\"roots\":{roots.size},\"symmetries\":{G.length},\"nodes\":{nodes},\"seconds\":{secs},\"kernel\":\"lean-cdcert-stream-fast\"}"

def main (args : List String) : IO UInt32 := do
  match ← run args with
  | .ok s => IO.println s; return 0
  | .error e => IO.eprintln s!"REJECT {e}"; return 2
