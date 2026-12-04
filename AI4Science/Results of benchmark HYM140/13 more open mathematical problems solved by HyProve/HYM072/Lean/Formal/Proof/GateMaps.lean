import Formal.PortableFormula
import Formal.BooleanMaps
import Formal.ListAccess
import Formal.Proof.PortableFormula
import Formal.Proof.MapAlgebra
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {S : Format}

theorem flip_map {f : S.Val→ℕ} (F : Maps S natural f) : Maps S gate (fun x => Gate.flip (f x)) := by
  have records := pair (constant S natural 0) (pair (constant S natural 0) (pair (constant S natural 0) F))
  have bytes := as_bits records
  exact read_bits bytes
theorem controlled_map {a t : S.Val→ℕ} (A : Maps S natural a) (T : Maps S natural t) :
    Maps S gate (fun x => Gate.controlled (a x) (t x)) := by
  have records := pair (constant S natural 1) (pair A (pair (constant S natural 0) T))
  have bytes := as_bits records
  exact read_bits bytes
theorem toffoli_map {a b t : S.Val→ℕ} (A : Maps S natural a) (B : Maps S natural b) (T : Maps S natural t) :
    Maps S gate (fun x => Gate.toffoli (a x) (b x) (t x)) := by
  have records := pair (constant S natural 2) (pair A (pair B T))
  have bytes := as_bits records
  exact read_bits bytes

theorem rewire_map (A : Format) (h : (A.pair natural).Val→ℕ) (H : Maps (A.pair natural) natural h) :
    Maps (A.pair gate) gate (fun z => z.2.rewire (fun j => h (z.1,j))) := by
  let S := A.pair gate
  have records : Maps S quad (fun x => x.2.record) := compose (second A gate) (reencode (A:=gate) (B:=quad) (f:=Gate.record) (fun _ => rfl))
  have tag := left_map records
  have rr := right_map records
  have j := left_map rr
  have ss := right_map rr
  have k := left_map ss
  have t := right_map ss
  have a := compose (pair (first A gate) j) H
  have b := compose (pair (first A gate) k) H
  have c := compose (pair (first A gate) t) H
  have three := choose (eq_map tag (constant S natural 0)) (flip_map c)
    (choose (eq_map tag (constant S natural 1)) (controlled_map a c) (toffoli_map a b c))
  convert three using 1
  funext z
  rcases z with ⟨x,g⟩; cases g <;> simp [Gate.rewire,Gate.record,Function.comp_def]

theorem shift_map : Maps (natural.pair natural) natural (fun x => shift x.1 x.2) := by
  let S := natural.pair natural
  have d := first natural natural; have x := second natural natural
  have odd := eq_map (mod_map x (constant S natural 2)) (constant S natural 1)
  simpa only [shift,decide_eq_true_eq] using choose odd (add_map x (mul_map (constant S natural 2) d)) x

theorem placed_map : Maps ((natural.pair natural).pair natural) natural (fun x => place x.1.1 x.1.2 x.2) := by
  let C := natural.pair natural; let S := C.pair natural
  have base := first C natural; have i := second C natural
  have odd := eq_map (mod_map i (constant S natural 2)) (constant S natural 1)
  have half := div_map i (constant S natural 2)
  simpa only [place,decide_eq_true_eq] using choose odd (add_map (right_map base) half) (add_map (left_map base) half)

theorem renumbered_gates (A : Format) (f : (A.pair natural).Val→ℕ) (F : Maps (A.pair natural) natural f) :
    Maps (A.pair (sequence gate)) (sequence gate) (fun x => x.2.map (Gate.rewire (fun i => f (x.1,i)))) :=
  map_list A gate gate _ (.flip 0) (rewire_map A f F)

theorem shifted_gates {d : S.Val→ℕ} {gs : S.Val→List Gate} (D : Maps S natural d) (G : Maps S (sequence gate) gs) :
    Maps S (sequence gate) (fun x => (gs x).map (Gate.rewire (shift (d x)))) :=
  compose (pair D G) (renumbered_gates natural _ shift_map)
theorem gate_sequence {a b t : S.Val→ℕ} (op : BinOp) (A : Maps S natural a) (B : Maps S natural b) (T : Maps S natural t) :
    Maps S (sequence gate) (fun x => op.gates (a x) (b x) (t x)) := by
  cases op with
  | conj => exact singleton_map (toffoli_map A B T)
  | xor => exact append_lists (singleton_map (controlled_map A T)) (singleton_map (controlled_map B T))
  | disj =>
    exact append_lists (append_lists (singleton_map (controlled_map A T)) (singleton_map (controlled_map B T)))
      (singleton_map (toffoli_map A B T))
end HYM072.PortableFormula
