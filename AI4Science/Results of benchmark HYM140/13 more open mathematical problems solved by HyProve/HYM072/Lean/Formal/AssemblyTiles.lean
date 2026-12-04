import Formal.BankAssignments
namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan OccurrenceTiles PortEdgeRows

inductive Parameter | tp | tn | td | rp | rn | rd deriving DecidableEq
def parameterKey : Parameter → Public
  | .tp => .thetaP | .tn => .thetaN | .td => .thetaD | .rp => .rhoP | .rn => .rhoN | .rd => .rhoD
def parameterList : List Parameter := [.tp,.tn,.td,.rp,.rn,.rd]
def coefficient (axial : Bool) (t : Kind) : RatioExpr Unit :=
  formulaWords (fun _ => .ofWord (.input ())) (parameterFormula axial t)
def component (t : Kind) : Parameter → WordExpr Unit
  | .tp => (coefficient false t).pos | .tn => (coefficient false t).neg | .td => (coefficient false t).den
  | .rp => (coefficient true t).pos | .rn => (coefficient true t).neg | .rd => (coefficient true t).den
def prepared (t : Kind) (b : Bank) := bankBatch (fun _ => workKey .k) parameterKey (component t) b parameterList

inductive ShapeField | den | x | z | plus | minus | precision deriving DecidableEq
def shapeKey : ShapeField → Public
  | .den => .den | .x => .x | .z => .z | .plus => .plus | .minus => .minus | .precision => workKey .precision
def physicalShape : ShapeInput ShapeField := ⟨.input .den,.input .x,.input .z,.input .plus,.input .minus,.input .precision⟩
def tileKey (t : Kind) (i : TileField) : Public := .data (.tile t i)
def tileList : List TileField := [.x,.z,.plus,.minus,.fresh,.edges,.offP,.offN,.offD]
def tileComponent : TileField → WordExpr ShapeField
  | .x => .input .x | .z => .input .z | .plus => .input .plus | .minus => .input .minus
  | .fresh => freshWord physicalShape | .edges => countEdges (programRects physicalShape)
  | .offP => (offsetWords physicalShape).pos | .offN => (offsetWords physicalShape).neg | .offD => (offsetWords physicalShape).den
def cacheTile (t : Kind) (b : Bank) := bankBatch shapeKey (tileKey t) tileComponent b tileList
def tileReady (t : Kind) (K k : ℕ) (b : Bank) :=
  cacheTile t (PortCalibration.settingsBase (prepared t b) (tileSetting K k t))
end HYM072.AssemblyInput
