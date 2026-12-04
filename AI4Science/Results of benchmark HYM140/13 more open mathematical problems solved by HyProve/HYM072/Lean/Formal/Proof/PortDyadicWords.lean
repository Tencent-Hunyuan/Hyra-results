import Formal.PortDyadicWords
import Formal.Proof.PortArithmeticWords
import Formal.Proof.StraightProgram
import Formal.Proof.GammaWriter
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.BitArithmetic
open RegisterAction Encoding Polynomial

theorem precision_payload_length (x : ℚ) : (payload (⌈x⌉₊-1)).length=tolerancePower x := by
  rw [←BinaryWriter.normalized_payload]
  unfold tolerancePower; rw [←BinaryWriter.pred_digits_clog]
  generalize (⌈x⌉₊-1).bits=l
  cases l <;> simp

theorem dyadic_precision_register [DecidableEq R] (x : RatioExpr R) (field tmp dst : R)
    (ft : field≠tmp) (td : tmp≠dst) : ∃ a : Action R, ∃ P : Polynomial ℕ,∀ (s : Store R) (B : ℕ),
    let v := fun i => value (s i)
    0<x.den.eval v → (∀ i,(s i).length≤B) →
    Runs a s (Function.update (Function.update (Function.update s field []) tmp []) dst (tolerancePower (x.eval v)).bits) (P.eval B) := by
  obtain ⟨a,P,go⟩ := straight_program (precisionProgram x field tmp dst ft td)
  refine ⟨a,P,?_⟩; intro s B; dsimp only; intro den width
  apply go _ _ _ width
  have rd (n : ℕ) : readUInt (uint n)=some (n,[]) := by simpa using read_uint_code n []
  simp only [straightEval,precisionProgram,List.foldlM_cons,List.foldlM_nil,Instruction.eval,FieldLayout.write,
    WordExpr.eval,Operation.apply,numeral_eval,replacePair,Function.update_self,Function.update_idem,rd,
    List.length_reverse,ceiling_words _ _ den,bind,Option.map_some,Option.bind_some,pure]
  congr 3; exact precision_payload_length _

theorem binary_power_register [DecidableEq R] (count dst : R) (ne : count≠dst) :
    ∃ a : Action R,∃ P : Polynomial ℕ,∀ (s : Store R) (B : ℕ), (∀ i,(s i).length≤B) → value (s count)≤B →
    Runs a s (Function.update (Function.update s count []) dst (List.replicate (value (s count)) false++[true])) (P.eval B) := by
  obtain ⟨set,F,assign⟩ := straight_program ([.assign dst (.constant [true])] : List (Instruction R))
  obtain ⟨push,G,step⟩ := straight_program ([.push dst false] : List (Instruction R))
  let W : Polynomial ℕ := Polynomial.X+1
  let T : Polynomial ℕ := 8*Polynomial.X+4+(Polynomial.X+1)*(G.comp W+16*Polynomial.X+20)
  refine ⟨set.seq (push.counted count),F+T,?_⟩
  intro s B width cap
  let mid := Function.update s dst [true]
  let data j := Function.update (Function.update s count []) dst (List.replicate j false++[true])
  have a : Runs set s mid (F.eval B) := assign _ _ _ width rfl
  have entry : Function.update mid count []=data 0 := by funext i; by_cases h : i=dst <;> by_cases c : i=count <;> simp_all [mid,data,Function.update]
  have cnt : mid count=s count := Function.update_of_ne ne ..
  have run (j : ℕ) (lt : j<value (mid count)) : Runs push (data j) (data (j+1)) (G.eval (W.eval B)) := by
    rw [cnt] at lt
    apply step
    · intro i; change j<value (s count) at lt
      by_cases d : i=dst
      · subst i; simp [data,W,eval_add]; omega
      · by_cases c : i=count
        · subst i; simp [data,Function.update,d]
        · simp only [data,Function.update_of_ne d,Function.update_of_ne c,W,eval_add,eval_X,eval_one]; have := width i; omega
    · simp only [straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,Option.bind_some,pure,data,
        Function.update_self,Function.update_idem,List.replicate_succ]; rfl
  obtain ⟨k,uk,exec⟩ := run_counted count push mid data _ entry run
  rw [cnt] at uk exec
  have q := Nat.mul_le_mul (Nat.add_le_add_right cap 1) (by have := width count; omega :
    G.eval (W.eval B)+16*(s count).length+20≤G.eval (W.eval B)+16*B+20)
  have loop : Runs (push.counted count) mid (data (value (s count))) (T.eval B) :=
    ⟨k,by have := width count; simp only [T,eval_add,eval_mul,eval_one,eval_X,eval_comp,eval_ofNat]; omega,exec⟩
  simpa only [eval_add] using run_sequence _ _ _ _ _ _ _ a loop

theorem binary_power_value (k : ℕ) : value (List.replicate k false++[true])=2^k := by
  induction k with
  | zero => decide
  | succ k ih => simp only [List.replicate_succ,List.cons_append]; change 0+2*value (List.replicate k false++[true])=_; rw [ih,pow_succ]; omega

end HYM072.BitArithmetic
