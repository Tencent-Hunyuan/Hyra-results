import Formal.TileCache
namespace HYM072.OccurrenceTiles
open Encoding PortEdgeRows
abbrev Job := Kind × ℕ
def typedUse (K k : ℕ) (q : Kind × V) : PortUse V := ⟨q.2,angle K q.1,axis K q.1,tilePort K k q.1⟩
def labelJob (lab : V → ℕ) (q : Kind × V) : Job := (q.1,lab q.2)
def freshSum (K k : ℕ) (xs : List Job) := (xs.map fun j => (tilePort K k j.1).fresh).sum
def forwardRows (K k : ℕ) (endPos : ℕ) : List Job → List EdgeLabel
  | [] => []
  | p::tail =>
    let base := endPos-(tilePort K k p.1).fresh
    placedAt p.2 base (tileRows K k p.1)++forwardRows K k base tail

def totalByKind {A : Type} [AddCommMonoid A] (m M K : ℕ) (f : Kind → A) :=
  m • f .single+M • ((2*K) • f .clamp+f .left+f .right)
def pairJobs (n K j : ℕ) (e : EdgeLabel) : List Job :=
  List.replicate K (.clamp,n+2*j)++List.replicate K (.clamp,n+2*j+1)++[(.left,e.1),(.right,e.2)]
def wireJobs (z : OccWire) (K : ℕ) : List Job :=
  z.2.2.1.zipIdx.flatMap (fun q => pairJobs z.1 K q.2 q.1)++z.2.1.map (fun u => (.single,u))
def seedJob (n j : ℕ) (e : EdgeLabel) : List EdgeLabel :=
  let left := n+2*j
  [(left,e.1),(left+1,left),(left+1,e.2)]
def wireSeeds (z : OccWire) := z.2.2.1.zipIdx.flatMap (fun q => seedJob z.1 q.2 q.1)
end HYM072.OccurrenceTiles
