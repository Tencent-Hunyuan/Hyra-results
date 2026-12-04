import Formal.PortLayout
import Formal.Scale
namespace HYM072

def pinLabels (S a p n : ℕ) : PinVertex S a p n ≃ Fin ((S+(a+p))+(S+n)) :=
  let zero : PinZero S a p ≃ Fin (S+(a+p)) :=
    ((Equiv.refl (Fin S)).sumCongr finSumFinEquiv).trans finSumFinEquiv
  (zero.sumCongr finSumFinEquiv).trans finSumFinEquiv

def portNumber (L : PortLists) (S : ℕ) : ℕ :=
  (S+(L.transverse.length+L.positive.length))+(S+L.negative.length)

def portLabels (L : PortLists) (S : ℕ) : (Fin 3 ⊕ PortPins L S) ≃ Unit ⊕ Fin (2+portNumber L S) :=
  (((((Equiv.refl (Fin 3)).sumCongr (pinLabels S _ _ _)).trans finSumFinEquiv).trans
    (finCongr (show 3+portNumber L S=1+(2+portNumber L S) by omega))).trans finSumFinEquiv.symm).trans
      (finOneEquiv.sumCongr (Equiv.refl _))

def portScalar (s : PortSettings) (e S : ℕ) (L : PortLists) : ℚ :=
  let d : ℚ := s.den
  let x := s.xNum/d
  let z := s.zNum/d
  let M := e*d^2
  let C : ℚ := -(pinEdgeCount S L.transverse.length L.positive.length L.negative.length : ℚ)+
    (3/4)*L.transverse.length+(1/4)*L.positive.length+(9/2)*L.negative.length
  C - M*(1+x^2) - M*(1+z^2) + (9/2-15/4*transverseR x) +
    (5-19/(4*(1+z^2))-z/(1+z^2))

def assemblePort (s : PortSettings) (k : ℕ) : FixedPort :=
  let e := 2^(k+7)
  let L := portLists s e
  let S := portGraphScale L (1/(2:ℚ)^k)
  ⟨2+portNumber L S,relabel (portLabels L S) (portWithEdges L S),portScalar s e S L⟩

/-- The graph and offset are built before the external register is supplied. -/
def makePort (θ ρ ε : ℚ) : Option FixedPort :=
  let k := tolerancePower (200/ε)
  (calibratePort θ ρ (k+9)).map (fun s => assemblePort s k)
end HYM072
