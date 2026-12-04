import Formal.DenseLists
import Formal.Proof.DenseRows
import Formal.Proof.RegisterStages
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.DenseRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

private theorem bytes_bound (k : Section) (n B : ℕ) (xs : List Fraction) (c : xs.length≤B)
    (bytes : (xs.flatMap Fraction.bits).length≤B) : (k.bytes n xs).length≤B*(5*B+12) := by
  unfold Section.bytes
  rw [List.mapIdx_eq_zipIdx_map,List.flatMap_map]
  apply (chunk_width _ _ (5*B+12) ?_).trans (Nat.mul_le_mul_right _ (by simpa using c))
  intro e he
  have i := List.snd_lt_of_mem_zipIdx he
  obtain ⟨l,r,eq⟩ := List.append_of_mem (List.fst_mem_of_mem_zipIdx he)
  have w : e.1.bits.length≤B := by rw [eq] at bytes; simp only [List.flatMap_append,List.flatMap_cons,List.length_append] at bytes; omega
  exact (dense_field_size k e.1 n e.2).trans (by omega)

theorem dense_list_program (k : Section) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Base) (n B : ℕ)
    (xs : List Fraction) (t cnt : Bits),value (b .times)=n → b .tmp=[] →
    (∀ i,(b i).length≤B) → (xs.flatMap Fraction.bits++t).length≤B →
    value cnt=xs.length → cnt.length≤B → xs.length≤B →
    Runs a (clean (progress b k n []) (xs.flatMap Fraction.bits++t) cnt) (clean (progress b k n xs) t []) (P.eval B) := by
  obtain ⟨body,F,eval⟩ := straight_program k.write
  let U : Polynomial ℕ := 30*(X+1)^2; let G := F.comp U
  refine ⟨body.counted .count,8*X+4+(X+1)*(G+16*X+20),?_⟩
  intro b n B xs t cnt size tmp ww raw eq wc count
  let state := fun j => clean (progress b k n (xs.take j)) (suffix xs t j) []
  let start := clean (progress b k n []) (xs.flatMap Fraction.bits++t) cnt
  have ent : Function.update start .count []=state 0 := by funext i; cases i <;> simp [start,state,suffix,clean,Function.update]
  have big : B≤U.eval B := by simp [U]; nlinarith
  have each (j : ℕ) (lt : j<value (start .count)) : Runs body (state j) (state (j+1)) (G.eval B) := by
    have h : j<xs.length := lt.trans_eq eq
    let ys := xs.take j
    have cnt : ys.length≤B := by simp [ys]; omega
    have sub := congrArg (fun l : List Fraction => (l.flatMap Fraction.bits).length) (List.take_append_drop j xs)
    simp only [List.flatMap_append,List.length_append] at sub raw
    have txt : (suffix xs t j).length≤B := by simp only [suffix,List.length_append]; omega
    have yslen : (ys.flatMap Fraction.bits).length≤B := by dsimp only [ys]; omega
    have cap := bytes_bound k n B ys cnt yslen
    have width (i : R) : (state j i).length≤U.eval B := by
      cases i with
      | text => exact txt.trans big
      | aux i =>
        cases i <;> first | exact (ww _).trans big |
          (change (wordNat ys.length).length≤_; apply (canonical_nat_width _).trans; simp [U]; nlinarith) |
          (change ((k.bytes n ys).reverse++b .leftOut).length≤_; have l := ww Aux.leftOut; simp [U]; nlinarith)
      | _ => exact Nat.zero_le _
    rw [show G.eval B=F.eval (U.eval B) by simp [G]]
    apply eval _ _ _ width
    have hd : suffix xs t j=xs[j].bits++suffix xs t (j+1) := by unfold suffix; rw [List.drop_eq_getElem_cons h,List.flatMap_cons,List.append_assoc]
    simpa only [state,hd,List.take_succ_eq_append_getElem h] using dense_row_step k b (suffix xs t (j+1)) (xs.take j) xs[j] n size tmp
  obtain ⟨j,le,exec⟩ := run_counted .count body start state (G.eval B) ent each
  change j≤8*cnt.length+4+(value cnt+1)*(G.eval B+16*cnt.length+20) at le
  have ub := Nat.mul_le_mul (show value cnt+1≤B+1 by omega) (show G.eval B+16*cnt.length+20≤G.eval B+16*B+20 by omega)
  refine ⟨j,by simp only [eval_add,eval_mul,eval_one,eval_X,eval_ofNat]; omega,?_⟩
  change StackProgram.Executes _ ⟨ready,fresh start⟩ j ⟨ready,fresh (state (value cnt))⟩ at exec
  simpa only [state,eq,List.take_length,suffix,List.drop_length,List.flatMap_nil,List.nil_append] using exec

theorem read_section (b : Base) (n : ℕ) (t : Bits) : straightEval sectionStart (clean b (uint n++t) [])=
    some (clean (begin b) t (wordNat n)) := by
  simp only [sectionStart,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,
    clean,replacePair,Function.update_of_ne (by decide : (Reg.text:R)≠.aux .total),read_uint_code,Option.map_some,bind,Option.bind_some,pure]
  congr 1; funext i; cases i with
  | aux u => cases u <;> rfl
  | _ => rfl

theorem fraction_section {Z : Type} (size : Z→ℕ) (b : Z→Base) (n : Z→ℕ) (k : Section) (xs : Z→List Fraction) (rest : Z→Bits)
    (hn : ∀ z,value (b z .times)=n z) (tmp : ∀ z,b z .tmp=[]) (cnt : ∀ z,(xs z).length≤size z) :
    PolyStage size (fun z => clean (b z) (uint (xs z).length++((xs z).flatMap Fraction.bits++rest z)) [])
      (fun z => clean (progress (begin (b z)) k (n z) (xs z)) (rest z) []) := by
  let mid := fun z => clean (begin (b z)) ((xs z).flatMap Fraction.bits++rest z) (wordNat (xs z).length)
  have first := stage_instructions size _ mid sectionStart (fun z => read_section (b z) (xs z).length _)
  apply stage_then first
  obtain ⟨a,P,run⟩ := dense_list_program k
  refine ⟨a,P,?_⟩; intro z B sz w
  have zero : progress (begin (b z)) k (n z) []=begin (b z) := by funext i; cases i <;> simp [progress,Section.bytes,begin]
  simpa only [zero,mid] using run (begin (b z)) (n z) B (xs z) (rest z) _ (hn z) (tmp z) (fun i => w (.aux i)) (w .text)
    (canonical_nat_value _) (w .count) ((cnt z).trans sz)
end HYM072.DenseRows
