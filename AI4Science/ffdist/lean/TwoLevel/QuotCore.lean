/-
TwoLevel/QuotCore.lean — executable quotient leaf 'Q' of the code checker (Mathlib-free, total, fuel-bounded).
v2-a frozen 8f6143da; v2-b adds keyHint / quotXh (the producer-supplied key) below.

A Q leaf at a node (sel, avail) carries only its packing ds (odd, pairwise-disjoint free neighbourhoods); the slack
s = W - |sel| - |ds| ∈ {0, 1, 2} is derived by the node (never read from the trace); s ≥ 3 is rejected. The checker
 * computes a 62-bit linear key (keys are naturals < 2^62, so unboxed; `keyOf`, UNTRUSTED: Gaussian elimination; the proof quantifies over every key, so a
 wrong key can only make the check fail, never pass wrongly), then
 * runs `quotCheck` (CHECKED): the key's fingerprint is constant on every packed domain, the goal fingerprint is
 nonzero, and no available column (s ≥ 1) and no two available columns (s = 2) hit the goal.
-/
import TwoLevel.ExecCore

namespace CDCert
namespace TwoLevel
namespace Exec
open CDCert.Fast

/-! ## Checked part -/

/-- `∀ i < n, p i` (no list allocation). -/
@[specialize] def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => if p i then allBelow p i else false

/-- Fingerprint of column c: xor of the keys (naturals < 2^62, so unboxed) of its detectors. -/
@[inline] def fpCol (M : Mx) (key : Array Nat) (c : Nat) : Nat :=
  (M.supp.getD c []).foldl (fun a d => a ^^^ key.getD d 0) 0

/-- Fingerprint of the syndrome (the odd detectors, read from the syndrome bytes). -/
def fpSynAux (key : Array Nat) (synd : ByteArray) : Nat → Nat → Nat
  | 0, a => a
  | d + 1, a => fpSynAux key synd d (if synd.get! d == 1 then a ^^^ key.getD d 0 else a)
def fpSyn (M : Mx) (key : Array Nat) (synd : ByteArray) : Nat := fpSynAux key synd M.m 0

/-- A domain is nonempty and the fingerprint is constant on it. -/
def domConst (M : Mx) (key : Array Nat) : List Nat → Bool
  | [] => false
  | b :: r => let f := fpCol M key b; r.all (fun x => fpCol M key x == f)

/-- Goal fingerprint: syndrome plus the first value of every domain. -/
def goalX (M : Mx) (key : Array Nat) (synd : ByteArray) (doms : List (List Nat)) : Nat :=
  doms.foldl (fun a D => a ^^^ fpCol M key (D.headD 0)) (fpSyn M key synd)

/-- Fingerprints of all columns. -/
def fpAllAux (M : Mx) (key : Array Nat) : Nat → Array Nat → Array Nat
  | 0, a => a
  | f + 1, a => fpAllAux M key f (a.push (fpCol M key (M.n - (f + 1))))
def fpAll (M : Mx) (key : Array Nat) : Array Nat := fpAllAux M key M.n (Array.mkEmpty M.n)

/-- Direct-mapped table of the fingerprints of the available columns (4096 buckets, full values compared). -/
@[inline] def bucket (v : Nat) : Nat := v % 4096
def tabIns (t : Array (List Nat)) (v : Nat) : Array (List Nat) := t.modify (bucket v) (v :: ·)
def tabHas (t : Array (List Nat)) (v : Nat) : Bool := (t.getD (bucket v) []).contains v
def fpTabAux (fps : Array Nat) (avail : ByteArray) : Nat → Array (List Nat) → Array (List Nat)
  | 0, t => t
  | c + 1, t => fpTabAux fps avail c (if avail.get! c == 1 then tabIns t (fps.getD c 0) else t)

/-- No available column hits the goal. -/
def singlesOK (fps : Array Nat) (avail : ByteArray) (goal : Nat) : Nat → Bool
  | 0 => true
  | c + 1 => if avail.get! c != 1 || fps.getD c 0 != goal then singlesOK fps avail goal c else false

/-- No available column hits the goal, and none has a partner in the table. -/
def pairsOK (fps : Array Nat) (avail : ByteArray) (goal : Nat) (t : Array (List Nat)) : Nat → Bool
  | 0 => true
  | c + 1 =>
    if avail.get! c != 1 || (fps.getD c 0 != goal && !tabHas t (fps.getD c 0 ^^^ goal)) then pairsOK fps avail goal t c
    else false

/-- The checked part of a Q leaf at slack s, for a given key. -/
def quotCheck (M : Mx) (key : Array Nat) (avail synd : ByteArray) (doms : List (List Nat)) (s : Nat) : Bool :=
  key.all (fun x => x >>> 62 == 0) && doms.all (domConst M key) &&
  let goal := goalX M key synd doms
  goal != 0 &&
  match s with
  | 0 => true
  | 1 => singlesOK (fpAll M key) avail goal M.n
  | 2 =>
    let fps := fpAll M key
    pairsOK fps avail goal (fpTabAux fps avail M.n (Array.replicate 4096 [])) M.n
  | _ => false

/-! ## Untrusted key search (lowest-pivot elimination over the local rows, 32-bit words) -/

@[inline] def mix (x : UInt64) : UInt64 :=
  let x := x + 0x9e3779b97f4a7c15
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

@[inline] def ctz32 (x : UInt32) : Nat := (x &&& (0 - x)).log2.toNat

/-- Local row numbering: loc[d] = 1 + local index (0 = not local); rows = local → detector. -/
def addLoc (loc : Array Nat) (rows : Array Nat) : List Nat → Array Nat × Array Nat
  | [] => (loc, rows)
  | d :: ds => if loc.getD d 1 == 0 then addLoc (loc.set! d (rows.size + 1)) (rows.push d) ds else addLoc loc rows ds

def locDom (M : Mx) : List Nat → Array Nat × Array Nat → Array Nat × Array Nat
  | [], lr => lr
  | x :: xs, lr => locDom M xs (addLoc lr.1 lr.2 (M.supp.getD x []))

/-- Toggle the local bits of a detector list in a word vector. -/
def togg (loc : Array Nat) : List Nat → Array UInt32 → Array UInt32
  | [], v => v
  | d :: ds, v =>
    let i := loc.getD d 0 - 1
    togg loc ds (v.modify (i / 32) (· ^^^ ((1 : UInt32) <<< (i % 32).toUInt32)))

/-- v[k] ^= basis[base + k] for k = w .. nw-1. -/
def xorRow (basis : Array UInt32) (base nw : Nat) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, v => v
  | f + 1, k, v => if k < nw then xorRow basis base nw f (k + 1) (v.modify k (· ^^^ basis.getD (base + k) 0)) else v

/-- Reduce v by the basis from word w on; returns the new pivot (if v is independent) and v. -/
def reduce (nw : Nat) (basis : Array UInt32) (piv : ByteArray) : Nat → Nat → Array UInt32 → Option (Nat × Array UInt32)
  | 0, _, _ => none
  | f + 1, w, v =>
    if w < nw then
      let x := v.getD w 0
      if x == 0 then reduce nw basis piv f (w + 1) v
      else
        let p := w * 32 + ctz32 x
        if piv.get! p == 1 then reduce nw basis piv f w (xorRow basis (p * nw) nw nw w v)
        else some (p, v)
    else none

/-- basis[base + k] := v[k] for k < nw. -/
def storeRow (v : Array UInt32) (base nw : Nat) : Nat → Array UInt32 → Array UInt32
  | 0, bs => bs
  | k + 1, bs => storeRow v base nw k (bs.set! (base + k) (v.getD k 0))

/-- Insert the differences (x vs the first value b) of one domain. -/
def insDom (nw : Nat) (loc : Array Nat) (sb : List Nat) (M : Mx) :
    List Nat → Array UInt32 × ByteArray → Array UInt32 × ByteArray
  | [], bp => bp
  | x :: xs, (basis, piv) =>
    let v := togg loc sb (togg loc (M.supp.getD x []) (Array.replicate nw 0))
    match reduce nw basis piv (nw * 33 + 2) 0 v with
    | none => insDom nw loc sb M xs (basis, piv)
    | some (p, v) => insDom nw loc sb M xs (storeRow v (p * nw) nw nw basis, piv.set! p 1)

def insAll (nw : Nat) (loc : Array Nat) (M : Mx) : List (List Nat) → Array UInt32 × ByteArray → Array UInt32 × ByteArray
  | [], bp => bp
  | [] :: Ds, bp => insAll nw loc M Ds bp
  | (b :: r) :: Ds, bp => insAll nw loc M Ds (insDom nw loc (M.supp.getD b []) M r bp)

/-- xor of kl at the set bits of a word (bit j ↦ index base + j). -/
def bitsXor (kl : Array Nat) (base : Nat) : Nat → UInt32 → Nat → Nat
  | 0, _, acc => acc
  | f + 1, x, acc => if x == 0 then acc else bitsXor kl base f (x &&& (x - 1)) (acc ^^^ kl.getD (base + ctz32 x) 0)

/-- xor of the local keys at the set bits of basis row p strictly above p (the row has no bits below p). -/
def rowKeyAux (basis : Array UInt32) (kl : Array Nat) (p nw : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | f + 1, k, acc =>
    if k < nw then
      let x0 := basis.getD (p * nw + k) 0
      let x := if k == p / 32 then x0 &&& ~~~((1 : UInt32) <<< (p % 32).toUInt32) else x0
      rowKeyAux basis kl p nw f (k + 1) (bitsXor kl (k * 32) 33 x acc)
    else acc

/-- Keys of the local rows, assigned from the highest local index down. -/
def localKeys (nw : Nat) (basis : Array UInt32) (piv : ByteArray) (rows : Array Nat) (seed : UInt64) :
    Nat → Array Nat → Array Nat
  | 0, kl => kl
  | p + 1, kl => localKeys nw basis piv rows seed p (kl.set! p
      (if piv.get! p == 1 then rowKeyAux basis kl p nw nw (p / 32) 0
       else (mix (seed ^^^ (rows.getD p 0).toUInt64) >>> 2).toNat))

def globalKeys (loc kl : Array Nat) (seed : UInt64) (m : Nat) : Nat → Array Nat → Array Nat
  | 0, key => key
  | f + 1, key =>
    let d := m - (f + 1)
    let i := loc.getD d 0
    globalKeys loc kl seed m f (key.push (if i == 0 then (mix (seed + 0x5851f42d4c957f2d * d.toUInt64) >>> 2).toNat
      else kl.getD (i - 1) 0))

/-- UNTRUSTED: a key annihilating the span of the domain differences (when the elimination is right). -/
def keyOf (M : Mx) (doms : List (List Nat)) (seed : UInt64) : Array Nat :=
  let (loc, rows) := doms.foldl (fun lr D => locDom M D lr) (Array.replicate M.m 0, #[])
  let L := rows.size
  let nw := (L + 31) / 32
  let (basis, piv) := insAll nw loc M doms (Array.replicate (L * nw + 1) 0, ByteArray.mk (Array.replicate (L + 1) 0))
  let kl := localKeys nw basis piv rows seed L (Array.replicate L 0)
  globalKeys loc kl seed M.m M.m (Array.mkEmpty M.m)

/-- Domains of a packing: available columns through each packed detector (as in `wipeX`). -/
def domsOf (M : Mx) (avail : ByteArray) (ds : List Nat) : List (List Nat) :=
  ds.map (fun d => (M.touch.getD d []).filter (fun c => avail.get! c == 1))

/-- The Q leaf: two key attempts (any key is sound). -/
def quotX (M : Mx) (avail synd : ByteArray) (ds : List Nat) (s : Nat) : Bool :=
  let doms := domsOf M avail ds
  quotCheck M (keyOf M doms 0x243f6a8885a308d3) avail synd doms s ||
  quotCheck M (keyOf M doms 0x13198a2e03707344) avail synd doms s

/-! ## v2-b: the key from a producer hint (the checker verifies it with `quotCheck`; X9a holds for every key) -/

/-- Seed of the shared default key: rows without a hint get `dfltK d = mix (HSEED ^^^ d) >>> 2`. -/
def HSEED : UInt64 := 0x243f6a8885a308d3
@[inline] def dfltK (d : Nat) : Nat := (mix (HSEED ^^^ d.toUInt64) >>> 2).toNat

def dfltAux : Nat → Nat → Array Nat → Array Nat
  | 0, _, a => a
  | f + 1, d, a => dfltAux f (d + 1) (a.push (dfltK d))

/-- The key: the default key with the hinted rows overwritten (out-of-range rows ignored, later pairs win). -/
def keyHint (m : Nat) (hint : List (Nat × Nat)) : Array Nat :=
  hint.foldl (fun k p => if p.1 < m then k.set! p.1 p.2 else k) (dfltAux m 0 (Array.mkEmpty m))

/-! ### The faster checked part `quotCheckF` : column supports as arrays
(precomputed once per prepass / task), fingerprints of available columns only, one pass over the columns with an
open-addressing table of the earlier available fingerprints (fail-closed: a full probe chain rejects). -/

/-- Column supports as arrays (built once per prepass / task by `mkQPre`). -/
structure QPre where
  suppA : Array (Array Nat)

def mkQPre (M : Mx) : QPre := ⟨M.supp.map List.toArray⟩

/-- Fingerprint of column c from its support array. -/
@[inline] def fpArr (P : QPre) (key : Array Nat) (c : Nat) : Nat :=
  (P.suppA.getD c #[]).foldl (fun a d => a ^^^ key.getD d 0) 0

def domConstF (P : QPre) (key : Array Nat) : List Nat → Bool
  | [] => false
  | b :: r => let f := fpArr P key b; r.all (fun x => fpArr P key x == f)

def goalF (P : QPre) (M : Mx) (key : Array Nat) (synd : ByteArray) (doms : List (List Nat)) : Nat :=
  doms.foldl (fun a D => a ^^^ fpArr P key (D.headD 0)) (fpSyn M key synd)

/-- Open addressing over 4096 slots holding value + 1 (0 = empty). Insertion: `none` if no slot within the fuel. -/
def insGo (t : Array Nat) (w : Nat) : Nat → Nat → Option (Array Nat)
  | 0, _ => none
  | f + 1, i => let x := t.getD i 0
    if x == 0 then some (t.set! i w) else if x == w then some t else insGo t w f ((i + 1) % 4096)
def hasGo (t : Array Nat) (w : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, i => let x := t.getD i 0
    if x == 0 then false else if x == w then true else hasGo t w f ((i + 1) % 4096)

/-- s = 1: no available column hits the goal. -/
def singlesF (P : QPre) (key : Array Nat) (avail : ByteArray) (goal : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | f + 1, c => if avail.get! c == 1 && fpArr P key c == goal then false else singlesF P key avail goal f (c + 1)

/-- s = 2, one pass: an available column must not hit the goal nor pair with an earlier available column. -/
def pairsF (P : QPre) (key : Array Nat) (avail : ByteArray) (goal : Nat) : Nat → Nat → Array Nat → Bool
  | 0, _, _ => true
  | f + 1, c, t =>
    if avail.get! c == 1 then
      let v := fpArr P key c
      if v == goal || hasGo t ((v ^^^ goal) + 1) 4096 ((v ^^^ goal) % 4096) then false
      else match insGo t (v + 1) 4096 (v % 4096) with
        | none => false
        | some t' => pairsF P key avail goal f (c + 1) t'
    else pairsF P key avail goal f (c + 1) t

/-- The faster checked part of a Q leaf (same accept condition as `quotCheck` up to table capacity). -/
def quotCheckF (P : QPre) (M : Mx) (key : Array Nat) (avail synd : ByteArray) (doms : List (List Nat)) (s : Nat) : Bool :=
  key.all (fun x => x >>> 62 == 0) && doms.all (domConstF P key) &&
  let goal := goalF P M key synd doms
  goal != 0 &&
  match s with
  | 0 => true
  | 1 => singlesF P key avail goal M.n 0
  | 2 => pairsF P key avail goal M.n 0 (Array.replicate 4096 0)
  | _ => false

/-- The Q leaf with a producer-supplied key hint (v2-b): no key search in the checker. -/
def quotXh (P : QPre) (M : Mx) (avail synd : ByteArray) (ds : List Nat) (s : Nat) (hint : List (Nat × Nat)) : Bool :=
  quotCheckF P M (keyHint M.m hint) avail synd (domsOf M avail ds) s

end Exec
end TwoLevel
end CDCert
