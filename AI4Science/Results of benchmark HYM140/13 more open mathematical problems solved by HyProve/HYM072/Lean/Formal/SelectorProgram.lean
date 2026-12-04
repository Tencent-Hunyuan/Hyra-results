import Formal.MultiplexVerifier
import Formal.SelectorIndex
namespace HYM072
open Matrix

structure WitnessPair (V : Type) where
  first : V
  second : V
  distinct : first≠second

def rationalInteraction (B : Matrix (Fin 4) (Fin 4) ℚ) : Interaction :=
  fun a b => ↑(B (pairLabelsEquiv a) (pairLabelsEquiv b))

noncomputable def programAcceptance {W C : Type} [DecidableEq W] [DecidableEq C] [Fintype C]
    (p : Bool × (W×C)→Bool × (W×C)) : Matrix W W ℂ := fun x y => ↑(acceptanceEntry p x y)

def pairBank {V : Type} [DecidableEq V] {M R S : ℕ} (edges : Fin M→WitnessPair V) (idle : WitnessPair V)
    (choice rest : CoinTable (2^R)) (s : Fin S) :=
  if hs : s.val<M then
    let e := edges ⟨s.val,hs⟩
    onPair e.first e.second e.distinct choice.physicalGate
  else onPair idle.first idle.second idle.distinct rest.physicalGate
end HYM072
