import Formal.PortBatch
import Formal.ChainFields
namespace HYM072
structure FieldRequest (W : Type) where
  site : W
  theta : ℚ
  rho : ℚ

def fieldUse {W : Type} (τ : ℚ) (p : FieldRequest W) : PortUse W :=
  ⟨p.site,p.theta,p.rho,(makePort p.theta p.rho τ).getD emptyPort⟩

def chainScale (K : ℕ) : ℚ := 11*K/2
def chainAlpha (L : ℚ) := 1/(16*L^3)
def chainEtaU (L : ℚ) := 5/4-1/(4*L)-1/(2*L^2)-25/(32*L^3)
def chainEtaV (L : ℚ) := 5/4-3/(4*L)-43/(16*L^2)+281/(64*L^3)
def chainChi (L : ℚ) := -2*L+2-3/(2*L)-13/(16*L^2)-487/(64*L^3)

def chainRequests {n M : ℕ} (K : ℕ) (u v : Fin M → Fin n) (j : Fin M) : List (FieldRequest (ChainSites n M)) :=
  List.replicate K ⟨.inr (j,false),0,-11/2⟩ ++ List.replicate K ⟨.inr (j,true),0,-11/2⟩ ++
    [⟨.inl (u j),0,-chainEtaU (chainScale K)⟩,⟨.inl (v j),0,-chainEtaV (chainScale K)⟩]

def assemblyRequests {n m M : ℕ} (K : ℕ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    List (FieldRequest (ChainSites n M)) :=
  (List.finRange M).flatMap (chainRequests K u v) ++
    List.ofFn (fun j => ⟨.inl (w j),chainAlpha (chainScale K),0⟩)

def assembleOccurrences {n m M : ℕ} (K : ℕ) (ε : ℚ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    PortOutput (ChainSites n M) :=
  applyPorts (chainGraph u v) ((assemblyRequests K w u v).map (fieldUse (ε/(K+1))))

def assemblyOffset {n m M : ℕ} (K : ℕ) (ε : ℚ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :=
  (assembleOccurrences K ε w u v).offset+M*chainChi (chainScale K)
end HYM072
