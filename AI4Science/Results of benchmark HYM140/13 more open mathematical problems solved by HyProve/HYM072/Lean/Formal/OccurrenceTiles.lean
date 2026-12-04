import Formal.PortMetadata
import Formal.OccurrenceReduction
set_option backward.isDefEq.respectTransparency false
namespace HYM072.OccurrenceTiles
open Encoding PortEdgeRows

inductive Kind | single | clamp | left | right deriving DecidableEq,Fintype

def angle (K : ℕ) : Kind → ℚ
  | .single => chainAlpha (chainScale K)
  | _ => 0

def axis (K : ℕ) : Kind → ℚ
  | .single => 0
  | .clamp => -11/2
  | .left => -chainEtaU (chainScale K)
  | .right => -chainEtaV (chainScale K)

def request (K : ℕ) (q : Kind × V) : FieldRequest V := ⟨q.2,angle K q.1,axis K q.1⟩
def chainPlan (K : ℕ) (u v : Fin M → Fin n) (j : Fin M) : List (Kind × ChainSites n M) :=
  List.replicate K (.clamp,.inr (j,false))++List.replicate K (.clamp,.inr (j,true))++
    [(.left,.inl (u j)),(.right,.inl (v j))]
def tilePlan (K : ℕ) (w : Fin m → Fin n) (u v : Fin M → Fin n) : List (Kind × ChainSites n M) :=
  (List.finRange M).flatMap (chainPlan K u v)++List.ofFn (fun j => (.single,.inl (w j)))
def seedRows (u v : Fin M → Fin n) : List EdgeLabel :=
  (List.finRange M).flatMap fun j =>
    let t := n+2*j.val
    [(t,(u j).val),(t+1,t),(t+1,(v j).val)]
def tileSetting (K k : ℕ) (t : Kind) :=
  (calibratePort (angle K t) (axis K t) (k+9)).getD ⟨1,0,0,0,0⟩
def tilePort (K k : ℕ) (t : Kind) := assemblePort (tileSetting K k t) k
def tileRows (K k : ℕ) (t : Kind) := numericRows (tileSetting K k t) (2^k)
end HYM072.OccurrenceTiles
