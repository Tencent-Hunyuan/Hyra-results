/- Puncturing check, executable core (Mathlib-free): the punctured parity-check matrix `Hp` (on the kept coordinates
`u`) is a GF(2) combination `N` of the rows of the full code's matrix `Hf`, and that combination vanishes on the
punctured coordinates. Soundness: CDCert/PunctProof.lean against CDCert/PunctSpec.lean. -/
import CDCert.CoreAll

namespace CDCert

/-- Sum (XOR) of the listed rows of `Hf`, as a Boolean vector over its columns. -/
def rowSum (touchF : Array (List Nat)) (n : Nat) (rows : List Nat) : Array Bool :=
  rows.foldl (fun a r => toggle a (touchF.getD r [])) (Array.replicate n false)

def keptMask (n : Nat) (u : Array Nat) : Array Bool :=
  u.toList.foldl (fun a c => a.setIfInBounds c true) (Array.replicate n false)

/-- Duplicate-free test for a list of naturals below `n`, with a marking array (O(length)); v2 replaces an O(n²)
`decide Nodup` that took > 20 min on 9,984 coordinates. -/
def nodupNatGo : List Nat → Array Bool → Bool
  | [], _ => true
  | c :: cs, seen => !(seen.getD c false) && nodupNatGo cs (seen.setIfInBounds c true)

def nodupNat (n : Nat) (l : List Nat) : Bool := nodupNatGo l (Array.replicate n false)

def punctOK (Hf Hp : Cols) (u : Array Nat) (N : Array (List Nat)) : Bool :=
  let touchF : Array (List Nat) := Hf.touch.map (fun l => l.map Fin.val)
  let kept := keptMask Hf.n u
  decide Hf.WF && decide Hp.WF && rowsOK Hp.m Hf.m N && decide (u.size = Hp.n) && u.all (· < Hf.n) &&
  nodupNat Hf.n u.toList &&
  (List.range Hp.m).all (fun i =>
    let v := rowSum touchF Hf.n (N.getD i [])
    (List.range Hp.n).all (fun c' => v.getD (u.getD c' 0) false == (Hp.supp.getD c' []).contains i) &&
    (List.range Hf.n).all (fun c => kept.getD c false || !v.getD c false))

end CDCert
