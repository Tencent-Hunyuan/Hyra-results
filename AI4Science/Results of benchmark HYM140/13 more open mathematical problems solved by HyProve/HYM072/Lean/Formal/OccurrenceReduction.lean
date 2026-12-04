import Formal.GraphExport
import Formal.AssemblyTheorem
namespace HYM072
open Encoding
def reductionScaleConstant : ℕ := 1536*80000

def portTolerance (m M : ℕ) (L g : ℚ) : ℚ :=
  1/2^(tolerancePower (2048*(m+2*(M:ℚ)+1)*L^3*(1/g)))

def chainSiteLabels (n M : ℕ) : ChainSites n M ≃ Fin (n+M*2) :=
  ((Equiv.refl (Fin n)).sumCongr (((Equiv.refl (Fin M)).prodCongr
    (show Bool ≃ Fin 2 from ⟨fun b => ⟨b.toNat,by cases b <;> decide⟩,fun i => i=1,
      by intro b; cases b <;> decide,by intro i; fin_cases i <;> decide⟩)).trans finProdFinEquiv)).trans finSumFinEquiv

def occurrenceOutput {n m M : ℕ} (N : ℕ) (a b : ℚ) (w : Fin m → Fin n) (u v : Fin M → Fin n) : GraphWire :=
  let K := chainCount reductionScaleConstant N (b-a)
  let L := chainScale K
  let ε := portTolerance m M L (b-a)
  let ps := (assemblyRequests K w u v).map (fieldUse (ε/(K+1)))
  let G := assembleOccurrences K ε w u v
  let lab := outputNumbering (chainSiteLabels n M) (chainGraph u v) ps
  let E := (lab.2.sumCongr (Equiv.refl (Fin N))).trans finSumFinEquiv
  let D := disjointGraph G.network.graph (isolatedGraph N).graph
  let β := assemblyOffset K ε w u v
  let α := chainAlpha L
  let η := α*(b-a)/16
  exportGraph E D (β+α*a+η) (β+α*b-η)
end HYM072
