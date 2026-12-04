import Formal.PortableFormula
import Formal.BooleanMaps
import Formal.ListAccess

namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {S : Format}

theorem flip_map {f : S.Val→ℕ} (F : Maps S natural f) : Maps S gate (fun x => Gate.flip (f x)) := by
  sorry


theorem controlled_map {a t : S.Val→ℕ} (A : Maps S natural a) (T : Maps S natural t) :
    Maps S gate (fun x => Gate.controlled (a x) (t x)) := by
  sorry


theorem toffoli_map {a b t : S.Val→ℕ} (A : Maps S natural a) (B : Maps S natural b) (T : Maps S natural t) :
    Maps S gate (fun x => Gate.toffoli (a x) (b x) (t x)) := by
  sorry


theorem rewire_map (A : Format) (h : (A.pair natural).Val→ℕ) (H : Maps (A.pair natural) natural h) :
    Maps (A.pair gate) gate (fun z => z.2.rewire (fun j => h (z.1,j))) := by
  sorry


theorem shift_map : Maps (natural.pair natural) natural (fun x => shift x.1 x.2) := by
  sorry


theorem placed_map : Maps ((natural.pair natural).pair natural) natural (fun x => place x.1.1 x.1.2 x.2) := by
  sorry


theorem renumbered_gates (A : Format) (f : (A.pair natural).Val→ℕ) (F : Maps (A.pair natural) natural f) :
    Maps (A.pair (sequence gate)) (sequence gate) (fun x => x.2.map (Gate.rewire (fun i => f (x.1,i)))) := by
  sorry


theorem shifted_gates {d : S.Val→ℕ} {gs : S.Val→List Gate} (D : Maps S natural d) (G : Maps S (sequence gate) gs) :
    Maps S (sequence gate) (fun x => (gs x).map (Gate.rewire (shift (d x)))) := by
  sorry


theorem gate_sequence {a b t : S.Val→ℕ} (op : BinOp) (A : Maps S natural a) (B : Maps S natural b) (T : Maps S natural t) :
    Maps S (sequence gate) (fun x => op.gates (a x) (b x) (t x)) := by
  sorry

end HYM072.PortableFormula
