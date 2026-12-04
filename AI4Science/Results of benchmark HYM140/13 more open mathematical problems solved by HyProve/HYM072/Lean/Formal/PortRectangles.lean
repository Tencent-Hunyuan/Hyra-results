import Formal.PortEdgeRows
namespace HYM072.PortEdgeRows
open Encoding
structure Rectangle (T : Type) where
  left : T
  height : T
  right : T
  width : T
structure Counts (T : Type) where
  anchors : T
  tx : T
  tz : T
  pc : T
  px : T
  pz : T
  nc : T
  nx : T
  nz : T

def rectangles (add : T → T → T) (c : ℕ → T) (b : Counts T) : List (Rectangle T) :=
  let a := add b.tx b.tz
  let p := add (add b.pc b.px) b.pz
  let n := add (add b.nc b.nx) b.nz
  let u := add (c 3) b.anchors
  let v := add u a
  let w := add v p
  let f := add w b.anchors
  [⟨c 0,c 1,c 1,c 1⟩,⟨c 2,c 1,c 0,c 1⟩,
   ⟨c 3,b.anchors,w,b.anchors⟩,⟨u,a,w,b.anchors⟩,⟨v,p,w,b.anchors⟩,⟨c 3,b.anchors,f,n⟩,
   ⟨c 1,c 1,u,b.tx⟩,⟨c 2,c 1,add u b.tx,b.tz⟩,
   ⟨v,b.pc,c 0,c 1⟩,⟨add v b.pc,b.px,c 1,c 1⟩,⟨add (add v b.pc) b.px,b.pz,c 2,c 1⟩,
   ⟨c 0,c 1,f,b.nc⟩,⟨c 1,c 1,add f b.nc,b.nx⟩,⟨c 2,c 1,add (add f b.nc) b.nx,b.nz⟩]

def actualCounts (s : PortSettings) (e S : ℕ) : Counts ℕ :=
  let x := pinZCount s.xNum s.den e
  let z := pinZCount s.zNum s.den e
  ⟨S,2*e*s.den*s.xNum,2*e*s.den*s.zNum,s.plus,posZCopies x,posZCopies z,s.minus,negZCopies x,negZCopies z⟩

def Rectangle.edges (r : Rectangle ℕ) := rect r.left r.height r.right r.width
def Rectangle.entry (r : Rectangle ℕ) (j : ℕ) : EdgeLabel := (r.left+j/r.width,r.right+j%r.width)
def Rectangle.count (r : Rectangle ℕ) := r.height*r.width
def atIndex : List (Rectangle ℕ) → ℕ → EdgeLabel
  | [],_ => (0,0)
  | r::rs,j => if j<r.count then r.entry j else atIndex rs (j-r.count)

end HYM072.PortEdgeRows
