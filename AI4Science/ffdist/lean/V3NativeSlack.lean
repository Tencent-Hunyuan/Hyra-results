import V3NativeState
import TwoLevel.ExecFastCore

namespace CDCert.V3.Native

/-- The S0 replay reads only the detector count and the canonical mask table. -/
def legacyView (P : Pre) : TwoLevel.ExecF.Pre :=
  ⟨P.m, P.mask, #[]⟩

/-- Replay an S0 certificate from maintained local domains. No touch-row scan,
 scratch allocation or incidence-table construction is needed here. -/
def slackCheck (P : Pre) (s : State) (ds : List Nat)
    (steps : List (Nat × Nat)) (td : Nat) : Bool :=
  decide (td < P.m) && steps.all (fun step => decide (step.1 < P.m)) &&
  let dsA := ds.toArray
  let D0 := dsA.map (fun e => s.loc.getD e 0)
  match TwoLevel.ExecF.stepsB (legacyView P) s.synd dsA steps D0 with
  | none => false
  | some D => D.any (· == 0) || TwoLevel.ExecF.termB (legacyView P) s.synd dsA D td

end CDCert.V3.Native
