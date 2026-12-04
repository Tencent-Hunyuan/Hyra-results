import Formal.BankCertificate
import Formal.GraphDecision
import Formal.GraphLabels
namespace HYM072
open Circuit Encoding

structure VerifierCode where
  witnesses : ℕ
  coins : ℕ
  selectors : ℕ
  gates : List Gate

def VerifierCode.action (v : VerifierCode) (q : BankConfig v.witnesses v.coins v.selectors) :
    BankConfig v.witnesses v.coins v.selectors :=
  decodeBank (fun j => run v.gates (bankInitial q) ((bankNumbering _ _ _) j).val)

noncomputable def VerifierCode.peak (v : VerifierCode) : ℝ := matrixPeak (programAcceptance v.action)

def halfCode : VerifierCode := ⟨0,0,0,[]⟩
def acceptCode : VerifierCode := ⟨0,1,0,swapPair 0 1⟩

def selectorCode (es : Fin M→WitnessPair (Fin n)) (idle : WitnessPair (Fin n))
    (C I : CoinTable (2^R)) (l : ℕ) : VerifierCode := ⟨n,R,l,bankProgram es idle C I l⟩

def graphCode (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ) (N K : ℕ) (z : GraphWire) : VerifierCode :=
  let a := z.2.2.1.value
  let b := z.2.2.2.value
  let G := graphOn z.1 z.2.1
  let M := G.edges.card
  if 2*N*K<b then acceptCode else if a < -(2*(N:ℚ)*K) then halfCode else
    if hm : 0<M then
      let R := coinPrecision (gammaExponent N K) (entryPrecision N M K (b-a)) (midpointPrecision (b-a))
      match tableForEdge approx N M K a b, checkedCoins idleLocal R with
      | some C, some I => selectorCode (witnessEdges G) (witnessEdges G ⟨0,hm⟩) C I (selectorWidth M)
      | _, _ => halfCode
    else if 0≤a then acceptCode else halfCode

def rawVerifier (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ) (Q : ℕ→ℚ) (K : ℕ) (w : Bits) : VerifierCode :=
  match graphField.decode w with
  | none => halfCode
  | some z => if graphCheck z && decide (1/Q w.length≤z.2.2.2.value-z.2.2.1.value)
    then graphCode approx w.length K z else halfCode
end HYM072
