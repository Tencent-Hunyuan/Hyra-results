/-
TwoLevel/ExecFastCore.lean — fast executable L1 task check (Mathlib-free, total, fuel-bounded), v1.
Paired with TwoLevel/ExecFastSpec.lean (statement only).

`ExecF.node1` is the frozen ExecCore v2 `Exec.node1` (8311e8b3) with four local replacements, everything else verbatim:
 1. S0 replay `wipeX` → `wipeB`: a domain is a Nat bitmask over the positions of touch[ds_j]; `covT[e*m+d]` holds the
 positions k of touch[e] whose column covers d (built from `cov M (incOf M)`), so a step is one AND per domain;
 2. packing `pack1` → `packP`: no available column lies in the touch lists of two packed detectors (pairwise table
 `shared[a*m+b]` = touch a ∩ touch b); the state is returned unchanged;
 3. `decide ds.Nodup` → `nodupN ds`;
 4. varint decoding `rdv` / `rdList` / `rdPairs` → `rdvF` / `rdListF` / `rdPairsAcc` (one-byte path inlined,
 accumulator lists).
The intended theorem (ExecFastSpec `Stmt_fastTask`): an accepted fast task is an accepted frozen `Exec.task1`, so the
proved X6–X8 apply unchanged.
-/
import TwoLevel.ExecCore

namespace CDCert
namespace TwoLevel
namespace ExecF
open CDCert.Fast CDCert.TwoLevel.Exec

/-! ## Precomputed tables (from M only) -/

/-- Bitmask of a predicate along a list: bit k is `p l[k]` (k < l.length), no bits above. -/
def pmask (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | c :: cs => (if p c then 1 else 0) + 2 * pmask p cs

/-- `pmask (avail[·] == 1)`, written out (no closure on the hot path, tail-recursive: `bit` = 2^k at position k). -/
def availMask (avail : ByteArray) : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | c :: cs, bit, acc => availMask avail cs (bit + bit) (if avail.get! c == 1 then acc + bit else acc)

structure Pre where
  m : Nat
  covT : Array Nat          -- covT[e*m+d] = pmask (· covers d) (touch e), for e, d < m
  shared : Array (List Nat) -- shared[a*m+b] = touch a ∩ touch b (a ≠ b), else []

def mkPre (M : Mx) : Pre :=
  let inc := incOf M
  ⟨M.m,
   Array.ofFn (fun i : Fin (M.m * M.m) => pmask (fun c => cov M inc c (i.val % M.m)) (M.touch.getD (i.val / M.m) [])),
   Array.ofFn (fun i : Fin (M.m * M.m) =>
     if i.val / M.m ≠ i.val % M.m then
       (M.touch.getD (i.val / M.m) []).filter (fun c => (M.touch.getD (i.val % M.m) []).contains c)
     else [])⟩

/-! ## Lever 3: Nodup on natural-number lists -/

def notIn (a : Nat) : List Nat → Bool
  | [] => true
  | b :: l => a != b && notIn a l

def nodupN : List Nat → Bool
  | [] => true
  | a :: l => notIn a l && nodupN l

/-! ## Lever 4: varint decoding -/

@[inline] def rdvF (data : ByteArray) (p : Nat) : Option (Nat × Nat) :=
  if p < data.size then
    let x := (data.get! p).toNat
    if x < 128 then some (x, p + 1) else rdv data p
  else none

def rdvsAcc (data : ByteArray) : Nat → Nat → List Nat → Option (List Nat × Nat)
  | 0, p, acc => some (acc.reverse, p)
  | k + 1, p, acc => match rdvF data p with
    | none => none
    | some (x, q) => rdvsAcc data k q (x :: acc)

def rdPairsAcc (data : ByteArray) : Nat → Nat → List (Nat × Nat) → Option (List (Nat × Nat) × Nat)
  | 0, p, acc => some (acc.reverse, p)
  | k + 1, p, acc => match rdvF data p with
    | none => none
    | some (a, q) => match rdvF data q with
      | none => none
      | some (b, r) => rdPairsAcc data k r ((a, b) :: acc)

@[inline] def rdListF (data : ByteArray) (p : Nat) : Option (List Nat × Nat) :=
  match rdvF data p with
  | none => none
  | some (n, q) => rdvsAcc data n q []

/-! ## Lever 1: bitmask S0 replay -/

/-- All domains j ≠ i at detector d: none if one is not fixed (some but not all of its columns cover d), else the
parity of the number of nonempty all-covering ones. -/
def scanB (P : Pre) (ds : Array Nat) (D : Array Nat) (d i : Nat) (j : Nat) (par : Bool) : Option Bool :=
  if h : j < D.size then
    if j == i then scanB P ds D d i (j + 1) par else
    let Dj := D[j]
    let x := P.covT.getD (ds.getD j 0 * P.m + d) 0 &&& Dj
    if x == 0 then scanB P ds D d i (j + 1) par
    else if x == Dj then scanB P ds D d i (j + 1) (!par)
    else none
  else some par
termination_by D.size - j

/-- One recorded step (d, i): domain i keeps its columns c with [c covers d] = (target ≠ fixed parity). -/
def stepB (P : Pre) (synd : ByteArray) (ds : Array Nat) (D : Array Nat) (s : Nat × Nat) : Option (Array Nat) :=
  let d := s.1
  let i := s.2
  if i < D.size then
    match scanB P ds D d i 0 false with
    | none => none
    | some par =>
      let tgt : Bool := synd.get! d == 1
      let Di := D.getD i 0
      let cv := P.covT.getD (ds.getD i 0 * P.m + d) 0 &&& Di
      some (D.set! i (if tgt != par then cv else Di ^^^ cv))
  else none

def stepsB (P : Pre) (synd : ByteArray) (ds : Array Nat) : List (Nat × Nat) → Array Nat → Option (Array Nat)
  | [], D => some D
  | s :: ss, D => match stepB P synd ds D s with
    | none => none
    | some D => stepsB P synd ds ss D

/-- Terminal detector: every domain fixed at td, and the parity of the all-covering ones differs from synd[td]. -/
def termB (P : Pre) (synd : ByteArray) (ds : Array Nat) (D : Array Nat) (td : Nat) : Bool :=
  match scanB P ds D td D.size 0 false with
  | none => false
  | some par => par != (synd.get! td == 1)

def wipeB (P : Pre) (M : Mx) (st : St1) (ds : List Nat) (steps : List (Nat × Nat)) (td : Nat) : Bool :=
  decide (td < P.m) && steps.all (fun s => decide (s.1 < P.m)) &&
  let dsA := ds.toArray
  let D0 := dsA.map (fun e => availMask st.avail (M.touch.getD e []) 1 0)
  match stepsB P st.synd dsA steps D0 with
  | none => false
  | some D => D.any (· == 0) || termB P st.synd dsA D td

/-! ## Lever 2: pairwise packing -/

def pairOK (P : Pre) (avail : ByteArray) (a : Nat) : List Nat → Bool
  | [] => true
  | b :: l => (P.shared.getD (a * P.m + b) []).all (fun c => avail.get! c == 0) && pairOK P avail a l

def packP (P : Pre) (avail : ByteArray) : List Nat → Bool
  | [] => true
  | a :: l => pairOK P avail a l && packP P avail l

/-! ## The L1 node (frozen `Exec.node1` with the four replacements) -/

section L1
variable (P : Pre) (M : Mx) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray) (cutsOK : Bool)

mutual
def node1 (fuel : Nat) (st0 : St1) : Option St1 :=
  let st := bump1 st0
  if st.pos < data.size then
    let t := (data.get! st.pos).toNat
    let p1 := st.pos + 1
    let w := st.chosen.length
    if t = 66 then -- 'B'
      match rdvF data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 then
          let choices := (M.touch.getD d []).filter (fun c => st.avail.get! c == 1)
          match fuel with
          | 0 => none
          | f + 1 => match kids1 f choices (setPos1 p2 st) with
            | none => none
            | some st' => some (restore1 choices st')
        else none
    else if t = 69 then -- 'E'
      match rdvF data p1 with
      | none => none
      | some (g, p2) =>
        if st.odd == 0 && st.logm != 0 && decide (g < G.size) &&
            list.contains (imageSorted (G.getD g #[]) st.chosen) then some (setPos1 p2 st) else none
    else if t = 90 then -- 'Z'
      if st.odd == 0 && st.logm == 0 then some (setPos1 p1 st) else none
    else if t = 87 then -- 'W'
      if decide (st.odd > 0) && decide (W ≤ w) then some (setPos1 p1 st) else none
    else if t = 75 then -- 'K'
      match rdvF data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 && (M.touch.getD d []).all (fun c => st.avail.get! c == 0)
        then some (setPos1 p2 st) else none
    else if t = 80 then -- 'P'
      match rdListF data p1 with
      | none => none
      | some (ds, p2) =>
        if decide (W - w < ds.length) && nodupN ds && ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1)
        then (if packP P st.avail ds then some (setPos1 p2 st) else none) else none
    else if t = 83 then -- 'S'
      match rdListF data p1 with
      | none => none
      | some (ds, p2) => match rdvF data p2 with
        | none => none
        | some (ns, p3) => match rdPairsAcc data ns p3 [] with
          | none => none
          | some (steps, p4) => match rdvF data p4 with
            | none => none
            | some (td, p5) =>
              if decide (ds.length = W - w) && decide (0 < ds.length) && nodupN ds &&
                  ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1) && wipeB P M st ds steps td
              then (if packP P st.avail ds then some (setPos1 p5 st) else none) else none
    else if t = 88 then -- 'X' (task cut)
      if cutsOK then
        some { setPos1 p1 st with cuts := ⟨st.avail, st.synd, st.odd, st.logm, st.chosen⟩ :: st.cuts }
      else none
    else none
  else none
termination_by (fuel, 0)

def kids1 (fuel : Nat) : List Nat → St1 → Option St1
  | [], st => some st
  | c :: cs, st =>
    match node1 fuel (sel1 M c st) with
    | none => none
    | some st' => kids1 fuel cs (desel1 M c st')
termination_by l => (fuel, l.length + 1)
end

/-- A task resumed from its cut snapshot (as the frozen `Exec.task1`): accepted, exactly consumed, no cuts. -/
def task1 (s : Snap) (fuel : Nat) : Bool :=
  match node1 P M W G list data false fuel ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩ with
  | none => false
  | some st => st.pos == data.size
end L1

end ExecF
end TwoLevel
end CDCert
