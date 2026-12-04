import Formal.CopyPacket
import Formal.Proof.CopySetup
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace CopyEdges
open RegisterAction BitArithmetic Encoding Polynomial

private theorem parse_fractions (base : Aux → Bits) (off edges : Bits) (a b : Fraction) :
    straightEval readThresholds (store base (a.bits++b.bits) [] off edges)=some
      (store (fractionRegisters a b base) [] [] off edges) := by
  simp only [straightEval,readThresholds,List.foldlM_cons,List.foldlM_nil,Instruction.eval,replacePair,
    store,Fraction.bits,List.singleton_append,List.cons_append,List.append_assoc,List.head?_cons,List.tail_cons,List.nil_append,
    show readUInt (uint b.denominator)=some (b.denominator,[]) by simpa using read_uint_code b.denominator [],
    Function.update_of_ne (by decide : Reg.text≠Reg.aux Aux.signA),Function.update_of_ne (by decide : Reg.text≠Reg.aux Aux.signB),
    Function.update_of_ne (by decide : Reg.text≠Reg.aux Aux.numA),Function.update_of_ne (by decide : Reg.text≠Reg.aux Aux.denA),
    Function.update_of_ne (by decide : Reg.text≠Reg.aux Aux.numB),Function.update_self,read_uint_code,Option.map_some,
    bind,Option.bind_some,pure]
  try simp only [show readUInt (uint b.denominator)=some (b.denominator,[]) by simpa using read_uint_code b.denominator []]
  congr 1; funext i; cases i <;> first | rfl | rename_i k; cases k <;> rfl

private theorem layout_eq (x : Data) (q : Fraction) (k : ℕ) (sg n d : Aux)
    (s : x (.aux sg)=[q.negative]) (hn : value (x (.aux n))=q.numerator)
    (hd : value (x (.aux d))=q.denominator) (hk : value (x (.aux .copies))=k) :
    (scaledLayout sg n d).write x=(affineThreshold k q 0).bits := by
  obtain ⟨b,v,den,hpos⟩ := q
  cases b <;> simp_all [scaledLayout,FieldLayout.write,WordExpr.eval,Operation.apply,WordExpr.numeral,product,
    word_value_unpack,unpack_payload,affineThreshold,signedNumerator,Fraction.bits,List.append_assoc,value,Int.natAbs_mul,
    mul_pos_iff_of_pos_left] <;> norm_num [unpack, Nat.cast_mul, mul_pos_iff, not_lt_of_ge (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))] <;> push_cast <;> simp [mul_pos_iff]

theorem copy_packet_program : ∃ a : Action Reg, ∃ P : Polynomial ℕ,
    ∀ (base : Aux → Bits) (off edges : Bits) (a₀ b₀ : Fraction) (k m N L : ℕ),
    base .temp=[] → value (base .copies)=k → value (base .edgeCount)=m → value (base .size)=N →
    (∀ i,(store base (a₀.bits++b₀.bits) [] off edges.reverse i).length≤L) →
    ∃ t,Runs a (store base (a₀.bits++b₀.bits) [] off edges.reverse) t (P.eval L) ∧
      t (.aux .output)=packetBody m edges k a₀ b₀ ∧ value (t .remaining)=k*N := by
  obtain ⟨a,P,compile⟩ := straight_program (readThresholds++writeThresholds)
  refine ⟨a,P,?_⟩; intro base off edges l h k m N L tmp hk hm hN sz
  let x := store (fractionRegisters l h base) [] [] off edges.reverse
  let f := writeThresholds.foldlM Instruction.eval x
  have val (n : ℕ) : value (payload n).reverse=n := by simp [word_value_unpack,unpack_payload]
  have left := layout_eq x l k .signA .numA .denA rfl (val _) (val _) hk
  have right := layout_eq x h k .signB .numB .denB rfl (val _) (val _) hk
  have c : value (x (.aux .copies))=k := hk
  have m' : value (x (.aux .edgeCount))=m := hm
  have empty : x (.aux .temp)=[] := tmp
  have written : ∃ t,f=some t ∧ t (.aux .output)=packetBody m edges k l h ∧
      t .remaining=Operation.result .mul (base .copies) (base .size) := by
    simp only [f,writeThresholds,List.foldlM_cons,List.foldlM_nil,Instruction.eval,FieldLayout.write,
      left,right,WordExpr.eval,WordExpr.digits,product,Operation.apply,bind,Option.bind_some,pure]
    refine ⟨_,rfl,?_,?_⟩
    · simp [Function.update,prefixed,packetBody,empty,c,m',show x .edges=edges.reverse by rfl,List.append_assoc]
    · rfl
  obtain ⟨t,eq,out,n⟩ := written
  refine ⟨t,compile _ _ L sz ?_,out,?_⟩
  · unfold straightEval; rw [List.foldlM_append]; change ((straightEval readThresholds _).bind _)=_
    rw [parse_fractions]; exact eq
  · rw [n,(kernel_value_and_size _ _ _).1]; change value (base .copies)*value (base .size)=_; rw [hk,hN]

end CopyEdges
end HYM072
