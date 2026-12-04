import Formal.AssemblyTiles
namespace HYM072.AssemblyInput
open BitArithmetic RegisterAction OccurrenceTiles Encoding

def tileView (b : Bank) (t : Kind) (i : TileField) := value (b (tileKey t i))
def cachedShape (h : TileField → ℕ) (den precision : ℕ) (i : ShapeField) : ℕ :=
  match i with
  | .den => den | .x => h .x | .z => h .z | .plus => h .plus | .minus => h .minus | .precision => precision
def tileValues (h : TileField → ℕ) (t : Kind) (K k : ℕ) :=
  physicalShape.matches (cachedShape h (2^(k+9)) (2^k)) (tileSetting K k t) (2^k) ∧
  h .fresh=(tilePort K k t).fresh ∧ h .edges=(tileRows K k t).length ∧ 0<h .offD ∧
  (((h .offP:ℚ)-h .offN)/h .offD)=(tilePort K k t).offset
def permanent : Public → Prop
  | .den | .data (.work _) | .data (.basic _) => True
  | _ => False
def tiled (ts : List Kind) (K k : ℕ) (b : Bank) := ts.foldr (fun t acc => tileReady t K k acc) b
def allTiles : List Kind := [.single,.clamp,.left,.right]
def assembledBank (z : OccWire) := tiled allTiles (countK z) (outerExp z) (scaled z)
end HYM072.AssemblyInput
