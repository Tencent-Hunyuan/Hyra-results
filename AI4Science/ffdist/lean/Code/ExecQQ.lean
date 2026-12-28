/-
Code/ExecQQ.lean — executable L1q search WITH the quotient leaf 'Q' (Mathlib-free, total, fuel-bounded). v2-b (v2-a was
12c50e36: 'Q' n d.. with the key searched by the checker; v2-b reads a key hint 'Q' n d.. k (r v)^k and verifies it).
Paired with Code/SpecQ.lean, Code/ExecSpecQ.lean and TwoLevel/QuotSpec+QuotCore.
v1's Code/ExecQ.lean (8ad13785) stays frozen and unchanged; `node1qq` / `kids1qq` / `prepass1qq` / `task1qq` are
v1's `node1q` / `kids1q` / `prepass1q` / `task1q` verbatim (renamed), plus ONE record:
 'Q' n d1..dn k (r v)^k : |ds| ≤ W - w, s := W - w - |ds| ≤ 2 (derived, never read), ds Nodup, every d odd and in
 range, `quotXh` (TwoLevel/QuotCore.lean: quotCheckF with the hinted key; the column-support arrays
 `mkQPre M` are built once per prepass / task) at slack s, then `pack1`.
Reused from v1 unchanged: `hideCols`, `rootSt1q`, the group tables (`grp`, `mem`) and every non-search check.
-/
import Code.ExecQ
import TwoLevel.QuotCore

namespace CDCert
namespace Code
namespace Exec
open CDCert.TwoLevel.Exec CDCert.Fast

section L1QQ
variable (M : Mx) (inc : ByteArray) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)
  (cutsOK : Bool) (grp : Array Nat) (mem : Array (List Nat)) (P : QPre)

mutual
/-- One L1q node with Q: v1's `node1q` verbatim, plus the record 'Q' (81). -/
def node1qq (fuel : Nat) (st0 : St1) : Option St1 :=
  let st := bump1 st0
  if st.pos < data.size then
    let t := (data.get! st.pos).toNat
    let p1 := st.pos + 1
    let w := st.chosen.length
    if t = 66 then -- 'B'
      match rdv data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 then
          let choices := (M.touch.getD d []).filter (fun c => st.avail.get! c == 1)
          match fuel with
          | 0 => none
          | f + 1 => match kids1qq f choices (setPos1 p2 st) with
            | none => none
            | some st' => some (restore1 choices st')
        else none
    else if t = 69 then -- 'E'
      match rdv data p1 with
      | none => none
      | some (g, p2) =>
        if st.odd == 0 && st.logm != 0 && decide (g < G.size) &&
            list.contains (imageSorted (G.getD g #[]) st.chosen) then some (setPos1 p2 st) else none
    else if t = 90 then -- 'Z'
      if st.odd == 0 && st.logm == 0 then some (setPos1 p1 st) else none
    else if t = 87 then -- 'W'
      if decide (st.odd > 0) && decide (W ≤ w) then some (setPos1 p1 st) else none
    else if t = 75 then -- 'K'
      match rdv data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 && (M.touch.getD d []).all (fun c => st.avail.get! c == 0)
        then some (setPos1 p2 st) else none
    else if t = 80 then -- 'P'
      match rdList data p1 with
      | none => none
      | some (ds, p2) =>
        if decide (W - w < ds.length) && decide ds.Nodup && ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1)
        then pack1 M ds (setPos1 p2 st) else none
    else if t = 83 then -- 'S'
      match rdList data p1 with
      | none => none
      | some (ds, p2) => match rdv data p2 with
        | none => none
        | some (ns, p3) => match rdPairs data ns p3 with
          | none => none
          | some (steps, p4) => match rdv data p4 with
            | none => none
            | some (td, p5) =>
              if decide (ds.length = W - w) && decide (0 < ds.length) && decide ds.Nodup &&
                  ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1) && wipeX M inc st ds steps td
              then pack1 M ds (setPos1 p5 st) else none
    else if t = 81 then -- 'Q': n d1..dn k (r v)^k; the slack s = W - w - n is derived here, never read from the trace;
      -- the k pairs are the producer's key hint (row r gets key v; other rows the default key), verified by quotCheck
      match rdList data p1 with
      | none => none
      | some (ds, p2) => match rdv data p2 with
        | none => none
        | some (k, p3) => match rdPairs data k p3 with
          | none => none
          | some (hint, p4) =>
            if decide (ds.length ≤ W - w) && decide (W - w - ds.length ≤ 2) && decide ds.Nodup &&
                ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1) &&
                quotXh P M st.avail st.synd ds (W - w - ds.length) hint
            then pack1 M ds (setPos1 p4 st) else none
    else if t = 88 then -- 'X' (task cut)
      if cutsOK then
        some { setPos1 p1 st with cuts := ⟨st.avail, st.synd, st.odd, st.logm, st.chosen⟩ :: st.cuts }
      else none
    else none
  else none
termination_by (fuel, 0)

/-- Children: column c is selected, and the other still-available columns of c's group are hidden for the
child's subtree only; afterwards they are restored and c stays excluded (sibling exclusion). -/
def kids1qq (fuel : Nat) : List Nat → St1 → Option St1
  | [], st => some st
  | c :: cs, st =>
    let others := (mem.getD (grp.getD c 0) []).filter (fun c' => c' != c && st.avail.get! c' == 1)
    match node1qq fuel (hideCols others (sel1 M c st)) with
    | none => none
    | some st' => kids1qq fuel cs (desel1 M c (restore1 others st'))
termination_by l => (fuel, l.length + 1)
end

/-- The prepass of root r: accepted record stream, exactly consumed. -/
def prepass1qq (keys : Array Nat) (r : Nat) (fuel : Nat) : Option St1 :=
  match node1qq M (incOf M) W G list data true grp mem (mkQPre M) fuel (rootSt1q M grp keys r) with
  | none => none
  | some st => if st.pos == data.size then some st else none

/-- A task resumed from its cut snapshot: accepted, exactly consumed, no cuts. -/
def task1qq (s : Snap) (fuel : Nat) : Bool :=
  match node1qq M (incOf M) W G list data false grp mem (mkQPre M) fuel
      ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩ with
  | none => false
  | some st => st.pos == data.size
end L1QQ

end Exec
end Code
end CDCert
