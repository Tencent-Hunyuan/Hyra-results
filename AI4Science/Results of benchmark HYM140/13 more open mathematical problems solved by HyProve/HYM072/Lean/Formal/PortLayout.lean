import Formal.PortCalibration
import Formal.MixedTheorem
import Formal.GraphLabels
namespace HYM072

structure PortLists where
  transverse : List (Fin 3)
  positive : List (Fin 3)
  negative : List (Fin 3)
  deriving Repr

def posZCopies (c : ℤ) : ℕ := (if c<0 then 13 else 9)*c.natAbs
def negZCopies (c : ℤ) : ℕ := (if c<0 then 3 else 2)*c.natAbs

def portLists (s : PortSettings) (e : ℕ) : PortLists :=
  let x := pinZCount s.xNum s.den e
  let z := pinZCount s.zNum s.den e
  ⟨List.replicate (2*e*s.den*s.xNum) 1 ++ List.replicate (2*e*s.den*s.zNum) 2,
   List.replicate s.plus 0 ++ List.replicate (posZCopies x) 1 ++ List.replicate (posZCopies z) 2,
   List.replicate s.minus 0 ++ List.replicate (negZCopies x) 1 ++ List.replicate (negZCopies z) 2⟩

abbrev PortPins (L : PortLists) (S : ℕ) := PinVertex S L.transverse.length L.positive.length L.negative.length
def portCore (L : PortLists) (S : ℕ) :=
  mixGraph S L.transverse.get L.positive.get L.negative.get

def workEdge (L : PortLists) (S : ℕ) (u v : Fin 3) :
    (Fin 3 ⊕ PortPins L S) × (Fin 3 ⊕ PortPins L S) := (.inl u,.inl v)

set_option synthInstance.maxSize 4096 in
/-- Two clamping edges have opposite orientations on the centre and different mediators. -/
def portWithEdges (L : PortLists) (S : ℕ) : OrderedGraph (Fin 3 ⊕ PortPins L S) where
  edges := insert (workEdge L S 0 1) (insert (workEdge L S 2 0) (portCore L S).edges)
  loopFree := by
    rintro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · simp [workEdge]
    rcases Finset.mem_insert.mp he with rfl|he
    · simp [workEdge]
    exact (portCore L S).loopFree e he

def portGraphScale (L : PortLists) (ε : ℚ) :=
  mixedPinScale L.transverse.length L.positive.length L.negative.length (3/4) (9/2) (-11/2) ε
end HYM072
