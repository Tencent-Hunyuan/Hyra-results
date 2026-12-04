import Formal.RangeWriter
import Formal.Proof.ScalarMaps
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Turing Polynomial Encoding
open FramedMachine (frame)

theorem frame_length (x y : Bits) : (frame x y).length=2*x.length+1+y.length := by
  simp [frame,List.length_flatMap,List.map_const',List.sum_replicate]; omega

theorem map_output_length {A B : Format} {f : A.Val→B.Val} (F : Maps A B f) :
    ∃ P : ℕ[X],∀ x,(B.bits (f x)).length≤P.eval (A.bits x).length := by
  obtain ⟨M⟩ := F
  refine ⟨X+M.time*C (MachineCleanup.maxPush M.tm),fun x => ?_⟩
  simpa only [List.length_map,eval_add,eval_mul,eval_C,eval_X] using
    SequenceMachine.output_size_from_steps M.tm _ _ _ (M.outputsFun x)

theorem initial_iteration (Z A : Format) (s : Z.Val→ℕ→A.Val) (init : Maps Z A (fun x => s x 0))
    (k : Z.Val→ℕ) (K : Maps Z natural k) (f : A.Val→A.Val) (F : Maps A A f)
    (next : ∀ x i,i≤k x→f (s x i)=s x (i+1)) (P Q : ℕ[X])
    (pad : ∀ x,(Z.bits x).length≤(A.bits (s x 0)).length)
    (count : ∀ x,k x≤P.eval (Z.bits x).length)
    (width : ∀ x i,i≤k x→(A.bits (s x i)).length≤Q.eval (Z.bits x).length) :
    Maps Z A (fun x => s x (k x+1)) := by
  let input : Format := ⟨Z.Val,fun x => uint (k x)++A.bits (s x 0)⟩
  let counted : Format := ⟨Z.Val,fun x => unarySize (k x)++A.bits (s x 0)⟩
  have one : Maps Z input id := read_bits (append_maps (as_bits K) (as_bits init))
  obtain ⟨clk,time,eq⟩ := binary_loop_clock k _ P (fun x => (count x).trans (nat_poly_mono P
    ((pad x).trans (List.length_append .. ▸ Nat.le_add_left ..))))
  have two : Maps input counted id := from_machine _ _ _ _ time eq
  obtain ⟨M⟩ := F
  have three : Maps counted A (fun x => s x (k x+1)) :=
    IteratedMachine.bounded_iteration A.bits f M k s next Q (fun x i h => (width x i h).trans (nat_poly_mono Q
      ((pad x).trans (List.length_append .. ▸ Nat.le_add_left ..))))
  exact compose (compose one two) three

private theorem range_step (A : Format) (row : (A.pair natural).Val→Bits) (F : Maps (A.pair natural) raw row) :
    Maps (rangeState A) (rangeState A) (advanceRange A row) := by
  let S := rangeState A
  have base : Maps S A Prod.fst := first .. 
  have rem : Maps S (natural.pair (raw.pair raw)) Prod.snd := second ..
  have idx := compose rem (first natural (raw.pair raw))
  have now := compose (compose rem (second natural (raw.pair raw))) (second raw raw)
  have more := compose (pair base idx) F
  have inc := apply_operation BitArithmetic.Operation.add idx (constant S natural 1)
  exact pair base (pair inc (pair now (append_maps now more)))

private theorem ranges_length (w : ℕ→Bits) (n B : ℕ) (h : ∀ i,i<n→(w i).length≤B) :
    (ranges w n).length≤n*B := by
  induction n with
  | zero => simp [ranges]
  | succ n ih =>
    have tail := h n (by omega)
    have head := ih (fun i hi => h i (by omega))
    simp only [ranges,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.succ_mul] at *
    omega

theorem range_writer (A : Format) (row : (A.pair natural).Val→Bits) (F : Maps (A.pair natural) raw row)
    (n : A.Val→ℕ) (N : Maps A natural n) (P : ℕ[X]) (count : ∀ x,n x≤P.eval (A.bits x).length) :
    Maps A raw (fun x => ranges (fun j => row (x,j)) (n x)) := by
  let S := rangeState A
  let s := rangeAt A row
  have init : Maps A S (fun x => s x 0) :=
    pair (identity A) (pair (constant A natural 0) (pair (constant A raw []) (constant A raw [])))
  have next (x i) (_ : i≤n x) : advanceRange A row (s x i)=s x (i+1) := by
    simp [s,rangeAt,advanceRange,ranges,List.range_succ]
  obtain ⟨D,output⟩ := map_output_length F
  let J : ℕ[X] := 2*(P+1)+1
  let W : ℕ[X] := D.comp (2*X+1+J)
  let Q : ℕ[X] := 2*X+1+(2*J+1+(2*(P*W)+1+P*W))
  have size (x i) (hi : i≤n x) : (S.bits (s x i)).length≤Q.eval (A.bits x).length := by
    let L := (A.bits x).length
    have m : i≤P.eval L := hi.trans (count x)
    have digits (j : ℕ) (h : j≤ i) : (uint j).length≤J.eval L := by
      have g := crude_uint_size j
      simp only [J,eval_add,eval_mul,eval_ofNat,eval_one]; omega
    have each (j : ℕ) (h : j< i) : (row (x,j)).length≤W.eval L := by
      apply (output (x,j)).trans
      rw [show W.eval L=D.eval ((2*X+1+J).eval L) from eval_comp ..]
      apply nat_poly_mono D
      change (frame (A.bits x) (uint j)).length≤_
      rw [frame_length]
      simp only [eval_add,eval_mul,eval_one,eval_ofNat,eval_X]
      have := digits j h.le; dsimp [L] at *; omega
    have pref (j : ℕ) (hj : j≤ i) : (ranges (fun k => row (x,k)) j).length≤P.eval L*W.eval L :=
      (ranges_length _ j _ (fun k h => each _ (lt_of_lt_of_le h hj))).trans (Nat.mul_le_mul_right _ (hj.trans m))
    have a := pref (i-1) (by omega); have b := pref i le_rfl; have c := digits i le_rfl
    simp only [S,rangeState,s,rangeAt,Format.pair,frame_length,natural,raw,id_eq,Q,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
    change 2*L+1+(2*(uint i).length+1+_)≤2*L+1+(2*J.eval L+1+(2*(P.eval L*W.eval L)+1+P.eval L*W.eval L))
    omega
  have pad (x) : (A.bits x).length≤(S.bits (s x 0)).length := by
    change _≤(frame (A.bits x) _).length; rw [frame_length]; omega
  have all := initial_iteration A S s init n N _ (range_step A row F) next P Q pad count size
  have take := compose (compose (second A (natural.pair (raw.pair raw))) (second natural (raw.pair raw))) (first raw raw)
  have ret := compose all take
  simpa [s,rangeAt,Function.comp_def] using ret
end HYM072.PolynomialMaps
