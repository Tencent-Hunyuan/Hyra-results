import Formal.Pauli
import Mathlib.Analysis.Matrix.Spectrum

namespace HYM072

/-- Chain fibre with (c,d) ordered as 00,10,01,11 as on p. 17. -/
noncomputable def rawFibre (L p r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2*L-1/2+(5/2)*(p+r), -p, -(1+r), 0;
     -p, 8-10*p+(5/2)*r, 0, -r;
     -(1+r), 0, 9+(5/2)*p-10*r, -p;
     0, -r, -p, 2*L+30-10*(p+r)]

noncomputable def alpha (L : ℝ) := 1/(16*L^3)
noncomputable def etaU (L : ℝ) := 5/4-1/(4*L)-1/(2*L^2)-25/(32*L^3)
noncomputable def etaV (L : ℝ) := 5/4-3/(4*L)-43/(16*L^2)+281/(64*L^3)
noncomputable def chi (L : ℝ) := -2*L+2-3/(2*L)-13/(16*L^2)-487/(64*L^3)

/-- Flip-free work qubits are in states 1-p and 1-r. -/
noncomputable def chainTarget (L p r : ℝ) :=
  chi L + alpha L * (2*p-1)*(2*r-1) + etaU L*(2*p-1) + etaV L*(2*r-1)

def bitValue (b : Bool) : ℝ := if b then 1 else 0

/-- Offdiagonal matrix elements impose identity on the spectator qubit. -/
def oneOn {α : Type*} [DecidableEq α] (i j : α) : ℚ := if i=j then 1 else 0

def pairIndex (a b : Bool) : Fin 4 := ⟨2*a.toNat + b.toNat, by cases a <;> cases b <;> decide⟩
def cBit (i : Fin 4) := i.val % 2 == 1
def dBit (i : Fin 4) := i.val / 2 == 1

/-- Direct sum of the three physical edge terms at fixed physical work bits. -/
def chainEdges (p r : Bool) (i j : Fin 4) : ℚ :=
  hStar (pairIndex (cBit i) (!p)) (pairIndex (cBit j) (!p)) * oneOn (dBit i) (dBit j) +
  hStar (pairIndex (dBit i) (cBit i)) (pairIndex (dBit j) (cBit j)) +
  hStar (pairIndex (dBit i) (!r)) (pairIndex (dBit j) (!r)) * oneOn (cBit i) (cBit j)

end HYM072
