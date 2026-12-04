import Formal.VerifierCode
import Formal.PromisePolynomial
namespace HYM072
open Polynomial
def precisionEnvelope {α : Type*} [Semiring α] (n k q : α) : α :=
  8+n+64*n*k+128*(n+1)*(q+1)
def verifierResources {α : Type*} [Semiring α] (t : α) : α :=
  let p := 1+16*(4+2*(4*t+26)+6*(t+2))
  let c := 6+2*(2+(t+2)*(4*p+8))
  let f := (t+1)*((5+2*c+p)+8*t+16)
  let w := t+(t+(t+1))
  4+(2*w+f)+(2*w*(6*f+1)+3*w)
noncomputable def verifierResourcePoly (Q : Polynomial ℚ) (K : ℕ) : Polynomial ℕ :=
  verifierResources (precisionEnvelope X (C K) (naturalMajorant Q))

def VerifierCode.Fits (v : VerifierCode) (B : ℕ) : Prop :=
  v.gates.length≤B ∧ v.witnesses+(v.coins+(v.selectors+1))≤B ∧
    (∀ g∈v.gates,g.Valid ∧ ∀ j,g.Uses j → j<B) ∧
    ∀ (q : BankConfig v.witnesses v.coins v.selectors) j, v.witnesses+(v.coins+(v.selectors+1))≤j →
      Circuit.run v.gates (bankInitial q) j=false
end HYM072
