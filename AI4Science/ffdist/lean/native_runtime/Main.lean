/- Streaming & framed TASK frontend. Certificate acceptance goes only through the
 closed guarded V3NativeEntry API and the kernel-proved pure functions in
 `native_runtime.VerifiedCore` (`parseMatrixTokens`, `checkFramedSlice`,
 `intervalsCover`, `checkWitnessCols`). -/
import V3NativeEntry
import native_runtime.VerifiedCore
import native_runtime.Parse

open V3Runtime V3Runtime.VerifiedCore CDCert.V3.Native

def reject (why : String) : IO UInt32 := do
  IO.eprintln s!"REJECT {why}"
  IO.println "{\"status\":\"REJECTED\"}"
  return 2

def infrastructure (why : String) : IO UInt32 := do
  IO.eprintln s!"INFRA {why}"
  IO.println "{\"status\":\"INFRA\"}"
  return 3

def readAllStream (h : IO.FS.Stream) : IO ByteArray := do
  let mut acc := ByteArray.empty
  repeat do
    let chunk ← h.read 16777216
    if chunk.isEmpty then break
    acc := acc ++ chunk
  return acc

def parseIntervals (a : Array String) (startIdx : Nat) : Except String (List (Nat × Nat)) := do
  let rem := a.size - startIdx
  if rem % 2 != 0 then
    .error "cover intervals require LO HI pairs"
  let mut out : Array (Nat × Nat) := #[]
  let mut i := startIdx
  while i < a.size do
    let some lo := a[i]!.toNat? | .error "cover interval start"
    let some hi := a[i + 1]!.toNat? | .error "cover interval end"
    out := out.push (lo, hi)
    i := i + 2
  return out.toList

def runMain (args : List String) : IO UInt32 := do
  let a := args.toArray
  if a.size == 4 && a[0]! == "--witness" then
    let start ← IO.monoMsNow
    let E ← match parseMatrix (← IO.FS.readFile a[1]!) with
      | .ok E => pure E
      | .error why => return ← reject why
    let cols ← match parseWitnessCols (← IO.FS.readFile a[2]!) with
      | .ok cols => pure cols
      | .error why => return ← reject why
    let some d0 := a[3]!.toNat? | return ← reject "witness weight"
    if checkWitnessCols E cols d0 then
      let stop ← IO.monoMsNow
      IO.println s!"\{\"status\":\"WITNESS_VERIFIED\",\"weight\":{d0},\"m\":{E.m},\"k\":{E.k},\"n\":{E.n},\"ms\":{stop - start}}"
      return 0
    else
      return ← reject "witness check failed"
  if a.size ≥ 2 && a[0]! == "--cover" then
    let some ncuts := a[1]!.toNat? | return ← reject "cover cut count"
    let ivs ← match parseIntervals a 2 with
      | .ok ivs => pure ivs
      | .error why => return ← reject why
    if intervalsCover ncuts ivs then
      IO.println s!"\{\"status\":\"COVER_VERIFIED\",\"cuts\":{ncuts},\"intervals\":{ivs.length}}"
      return 0
    else
      return ← reject "intervals do not cover [0, cuts)"
  if !((a.size == 10 && a[0]! == "--l1s") ||
       (a.size == 11 && a[0]! == "--l1f") ||
       (a.size == 6 && a[0]! == "--prepare")) then
    return ← reject "usage: --l1s E.matrix E.order E.witness list.txt W ROOTPOS PREPASS FROM TO; --l1f ... FROM TO FRAMED_BIN; --prepare ... W; --cover NCUTS LO HI ...; --witness E.matrix COLS_FILE D0"
  let start ← IO.monoMsNow
  let c ← match ← loadInputs a with
    | .ok c => pure c
    | .error why => return ← reject why
  let some Q := prepare c.E c.W c.keys c.roots c.G c.out |
    return ← reject "input preparation guard"
  let prepared ← IO.monoMsNow
  if a[0]! == "--prepare" then
    IO.println s!"\{\"status\":\"PREPARED\",\"m\":{c.E.m},\"k\":{c.E.k},\"n\":{c.E.n},\"max_touch\":{Q.P.maxTouch},\"fast32_ready\":{Q.fastPre.isSome},\"ms\":{prepared - start}}"
    return 0
  let some rootId := a[6]!.toNat? | return ← reject "root position"
  let some first := a[8]!.toNat? | return ← reject "task interval start"
  let some stop := a[9]!.toNat? | return ← reject "task interval end"
  let pre ← IO.FS.readBinFile a[7]!
  let fuel := c.W + 4
  let some cutList := prepareCuts Q rootId pre fuel |
    return ← reject "canonical prepass"
  let cuts := cutList.toArray
  if !(first ≤ stop && stop ≤ cuts.size) then
    return ← reject "task interval outside canonical cuts"
  let prepassEnd ← IO.monoMsNow
  if a[0]! == "--l1f" then
    let stream ← if a[10]! == "-" then
        readAllStream (← IO.getStdin)
      else
        IO.FS.readBinFile a[10]!
    let some taskNodes := checkFramedSlice Q cuts first stop stream fuel |
      return ← reject "framed task slice verification"
    let endTime ← IO.monoMsNow
    IO.println s!"\{\"status\":\"L1_TASKS_VERIFIED\",\"mode\":\"framed\",\"root_position\":{rootId},\"cuts\":{cuts.size},\"from\":{first},\"to\":{stop},\"task_nodes\":{taskNodes},\"fast32_ready\":{Q.fastPre.isSome},\"prepare_ms\":{prepared - start},\"prepass_ms\":{prepassEnd - prepared},\"task_ms\":{endTime - prepassEnd},\"ms\":{endTime - start}}"
    return 0
  let input ← IO.getStdin
  let mut taskNodes := 0
  for j in [first:stop] do
    let body ← match ← readFrame input with
      | .ok (some body) => pure body
      | .ok none => return ← infrastructure s!"stream ended before task {j}"
      | .error why => return ← infrastructure s!"task {j}: {why}"
    let some cut := cuts[j]? | return ← reject "canonical cut lookup"
    let some nodes := checkTaskCount Q cut body fuel |
      return ← reject s!"task {j}"
    taskNodes := taskNodes + nodes
  match ← readFrame input with
  | .ok none => pure ()
  | .ok (some _) => return ← infrastructure "frames after the requested interval"
  | .error why => return ← infrastructure s!"after requested interval: {why}"
  let endTime ← IO.monoMsNow
  IO.println s!"\{\"status\":\"L1_TASKS_VERIFIED\",\"root_position\":{rootId},\"cuts\":{cuts.size},\"from\":{first},\"to\":{stop},\"task_nodes\":{taskNodes},\"fast32_ready\":{Q.fastPre.isSome},\"prepare_ms\":{prepared - start},\"prepass_ms\":{prepassEnd - prepared},\"task_ms\":{endTime - prepassEnd},\"ms\":{endTime - start}}"
  return 0

def main (args : List String) : IO UInt32 := do
  try runMain args
  catch error => infrastructure (toString error)
