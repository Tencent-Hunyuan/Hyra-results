import Formal.LocalProgramMaps
import Formal.Proof.ProgramMaps
import Formal.Proof.CoinGateMaps
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortableFormula
open Circuit PolynomialMaps Encoding
variable {A : Format}

theorem local_program_map {R : A.Val→ℕ} {T : (x : A.Val)→CoinTable (2^(R x))} (access : TableAccess A R T) :
    Maps A (sequence gate) (fun x => (T x).reversibleProgram) := by
  let S := A.pair natural
  have pull := table_pull access (first A natural)
  let j : (z : S.Val)→Fin (R z.1+3) := fun z => ⟨z.2%(R z.1+3),Nat.mod_lt _ (by omega)⟩
  have J : Maps S natural (fun z => (j z).val) :=
    mod_map (second A natural) (add_map pull.precision (constant S natural 3))
  have e := coin_gate_bit_map pull j J
  exact inplace_map A _ (add_map access.precision (constant A natural 3)) (small_add access.bound (small_const A 3))
    (fun x => (T x).gateBit) _ e.1 (by intro x i; simp [j,Nat.mod_eq_of_lt i.isLt])

theorem record_writer : Maps gate raw (fun g => gateRecordField.write g.record) := by
  have r := reencode (A:=gate) (B:=quad) (f:=Gate.record) (fun _ => rfl)
  exact append_maps (as_bits (left_map r)) (append_maps (as_bits (left_map (right_map r)))
    (append_maps (as_bits (left_map (right_map (right_map r)))) (as_bits (right_map (right_map (right_map r))))))

theorem verifier_writer {n r l : A.Val→ℕ} {gs : A.Val→List Gate}
    (N : Maps A natural n) (R : Maps A natural r) (L : Maps A natural l) (G : Maps A (sequence gate) gs) :
    Maps A verifierFormat (fun x => ⟨n x,r x,l x,gs x⟩) := by
  have body := compose (pair (identity A) G) (list_flat_writer A gate _ (.flip 0) (compose (second A gate) record_writer))
  have count := compose G (list_length gate)
  have out := append_maps (as_bits N) (append_maps (as_bits R) (append_maps (as_bits L) (append_maps (as_bits count) body)))
  apply read_bits
  convert out using 1
  funext x
  simp [verifierFormat,VerifierCode.bits,verifierRecordField,Field.pair,Field.list,Function.comp_def,intField,natural,List.flatMap_map]
  rfl
end HYM072.PortableFormula
