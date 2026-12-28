/- Fuel-structural copies of the frozen `node1`/`kids1` and `node2`/`kids2`, proved equal to them. The frozen
functions use well-founded recursion, which the kernel does not evaluate; the copies let the toys be checked by
`decide +kernel`. Nothing here is used by the X-proofs. -/
import TwoLevel.ExecCore
import Mathlib.Data.List.Sort

namespace CDCert.TwoLevel.Exec
open CDCert.Fast

/-- `imageSorted` with insertion sort (`List.mergeSort` is also well-founded). -/
def imageSortedI (g : Array Nat) (l : List Nat) : List Nat := (l.map (fun c => g.getD c 0)).insertionSort (· ≤ ·)

theorem imageSorted_eqI (g : Array Nat) (l : List Nat) : imageSorted g l = imageSortedI g l :=
  List.mergeSort_eq_insertionSort (· ≤ ·) _

section L1
variable (M : Mx) (inc : ByteArray) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)
  (cutsOK : Bool)

/-- `kids1` with the child evaluator passed in (structural in the list). -/
def kidsL1 (nd : St1 → Option St1) : List Nat → St1 → Option St1
  | [], st => some st
  | c :: cs, st =>
    match nd (sel1 M c st) with
    | none => none
    | some st' => kidsL1 nd cs (desel1 M c st')

/-- `node1`, structural in the fuel. -/
def node1S : Nat → St1 → Option St1
  | fuel, st0 =>
  let st := bump1 st0
  if st.pos < data.size then
    let t := (data.get! st.pos).toNat
    let p1 := st.pos + 1
    let w := st.chosen.length
    if t = 66 then
      match rdv data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 then
          let choices := (M.touch.getD d []).filter (fun c => st.avail.get! c == 1)
          match fuel with
          | 0 => none
          | f + 1 => match kidsL1 M (node1S f) choices (setPos1 p2 st) with
            | none => none
            | some st' => some (restore1 choices st')
        else none
    else if t = 69 then
      match rdv data p1 with
      | none => none
      | some (g, p2) =>
        if st.odd == 0 && st.logm != 0 && decide (g < G.size) &&
            list.contains (imageSortedI (G.getD g #[]) st.chosen) then some (setPos1 p2 st) else none
    else if t = 90 then
      if st.odd == 0 && st.logm == 0 then some (setPos1 p1 st) else none
    else if t = 87 then
      if decide (st.odd > 0) && decide (W ≤ w) then some (setPos1 p1 st) else none
    else if t = 75 then
      match rdv data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < M.m) && st.synd.get! d == 1 && (M.touch.getD d []).all (fun c => st.avail.get! c == 0)
        then some (setPos1 p2 st) else none
    else if t = 80 then
      match rdList data p1 with
      | none => none
      | some (ds, p2) =>
        if decide (W - w < ds.length) && decide ds.Nodup && ds.all (fun d => decide (d < M.m) && st.synd.get! d == 1)
        then pack1 M ds (setPos1 p2 st) else none
    else if t = 83 then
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
    else if t = 88 then
      if cutsOK then
        some { setPos1 p1 st with cuts := ⟨st.avail, st.synd, st.odd, st.logm, st.chosen⟩ :: st.cuts }
      else none
    else none
  else none

theorem kids1_eqL (f : Nat) (hf : ∀ st, node1 M inc W G list data cutsOK f st = node1S M inc W G list data cutsOK f st) :
    ∀ cs st, kids1 M inc W G list data cutsOK f cs st = kidsL1 M (node1S M inc W G list data cutsOK f) cs st := by
  intro cs
  induction cs with
  | nil => intro st; rw [kids1]; rfl
  | cons c cs ih =>
    intro st
    rw [kids1, kidsL1, hf]
    generalize node1S M inc W G list data cutsOK f (sel1 M c st) = r
    cases r with
    | none => rfl
    | some st' => exact ih _

theorem node1_eqS : ∀ fuel st, node1 M inc W G list data cutsOK fuel st = node1S M inc W G list data cutsOK fuel st := by
  intro fuel
  induction fuel with
  | zero => intro st; rw [node1, node1S]; simp only [imageSorted_eqI]; rfl
  | succ f ih =>
    intro st
    rw [node1, node1S]
    simp only [kids1_eqL M inc W G list data cutsOK f ih, imageSorted_eqI]
    rfl

theorem prepass1_eqS (keys : Array Nat) (r fuel : Nat) : prepass1 M W G list data keys r fuel =
    match node1S M (incOf M) W G list data true fuel (rootSt1 M keys r) with
    | none => none
    | some st => if st.pos == data.size then some st else none := by
  unfold prepass1; rw [node1_eqS]; rfl

theorem task1_eqS (s : Snap) (fuel : Nat) : task1 M W G list data s fuel =
    match node1S M (incOf M) W G list data false fuel
        ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩ with
    | none => false
    | some st => st.pos == data.size := by
  unfold task1; rw [node1_eqS]; rfl
end L1

section L2
variable (MR : Mx) (cmap : Array Nat) (byCls : Array (List Nat)) (ne : Nat) (y : List Nat) (W : Nat) (data : ByteArray)

def kidsL2 (nd : St2 → Option St2) : List Nat → St2 → Option St2
  | [], st => some st
  | c :: cs, st =>
    match nd (sel2 MR cmap ne y c st) with
    | none => none
    | some st' => kidsL2 nd cs (desel2 MR cmap ne y c st')

def node2S : Nat → St2 → Option St2
  | fuel, st0 =>
  let st : St2 := { st0 with nodes := st0.nodes + 1 }
  if st.pos < data.size then
    let t := (data.get! st.pos).toNat
    let p1 := st.pos + 1
    if t = 66 then
      match rdv data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < MR.m) && st.synd.get! d == 1 then
          let choices := (MR.touch.getD d []).filter (fun c => st.avail.get! c == 1)
          match fuel with
          | 0 => none
          | f + 1 => match kidsL2 MR cmap ne y (node2S f) choices { st with pos := p2 } with
            | none => none
            | some st' => some (restore2 choices st')
        else none
    else if t = 90 then
      if decide (0 < st.w) && st.odd == 0 && st.logm == 0 then some { st with pos := p1 } else none
    else if t = 87 then
      if decide (st.odd > 0) && decide (W ≤ st.w) then some { st with pos := p1 } else none
    else if t = 68 then
      if y.any (fun k => st.cnt.getD k 0 == 0 && (byCls.getD k []).all (fun c => st.avail.get! c == 0))
      then some { st with pos := p1 } else none
    else if t = 85 then
      if decide (st.w < W) && decide (W - st.w < st.u) then some { st with pos := p1 } else none
    else if t = 75 then
      match rdv data p1 with
      | none => none
      | some (d, p2) =>
        if decide (d < MR.m) && st.synd.get! d == 1 && (MR.touch.getD d []).all (fun c => st.avail.get! c == 0)
        then some { st with pos := p2 } else none
    else if t = 80 || t = 84 then
      match rdList data p1 with
      | none => none
      | some (ds, p2) =>
        let base := decide ds.Nodup && ds.all (fun d => decide (d < MR.m) && st.synd.get! d == 1)
        let bound := if t = 80 then decide (W - st.w < ds.length) else
          decide (W - st.w < st.u + ds.length) &&
            ds.all (fun d => (MR.touch.getD d []).all (fun c => st.avail.get! c == 0 || !hotCol cmap ne y st c))
        if base && bound then pack2 MR ds { st with pos := p2 } else none
    else none
  else none

theorem kids2_eqL (f : Nat)
    (hf : ∀ st, node2 MR cmap byCls ne y W data f st = node2S MR cmap byCls ne y W data f st) :
    ∀ cs st, kids2 MR cmap byCls ne y W data f cs st = kidsL2 MR cmap ne y (node2S MR cmap byCls ne y W data f) cs st := by
  intro cs
  induction cs with
  | nil => intro st; rw [kids2]; rfl
  | cons c cs ih =>
    intro st
    rw [kids2, kidsL2, hf]
    generalize node2S MR cmap byCls ne y W data f (sel2 MR cmap ne y c st) = r
    cases r with
    | none => rfl
    | some st' => exact ih _

theorem node2_eqS : ∀ fuel st, node2 MR cmap byCls ne y W data fuel st = node2S MR cmap byCls ne y W data fuel st := by
  intro fuel
  induction fuel with
  | zero => intro st; rw [node2, node2S]; rfl
  | succ f ih =>
    intro st
    rw [node2, node2S]
    simp only [kids2_eqL MR cmap byCls ne y W data f ih]
    rfl

theorem l2OK_eqS (fuel : Nat) : l2OK MR cmap byCls ne y W data fuel =
    if 0 < data.size then
      (data.get! 0).toNat == 82 &&
      match rdv data 1 with
      | none => false
      | some (k0, p) =>
        y.contains k0 &&
        match kidsL2 MR cmap ne y (node2S MR cmap byCls ne y W data fuel) (byCls.getD k0 [])
            ⟨ByteArray.mk (Array.replicate MR.n 1), ByteArray.mk (Array.replicate MR.m 0),
              ByteArray.mk (Array.replicate MR.n 0), 0, 0, 0, Array.replicate ne 0, y.length, p, 0⟩ with
        | none => false
        | some st' => st'.pos == data.size
    else false := by
  unfold l2OK
  simp only [kids2_eqL MR cmap byCls ne y W data fuel (node2_eqS MR cmap byCls ne y W data fuel)]
  rfl
end L2

end CDCert.TwoLevel.Exec
