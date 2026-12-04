import Formal.BinaryTransfer
import Formal.Proof.FoldStack
import Mathlib.Tactic
namespace HYM072
namespace BitArithmetic
open StackProgram

private theorem push_execution [DecidableEq K] (ks : List K) (nodup : ks.Nodup) (t : K → List Bool) (v : Control Bool) :
    Executes (pushTo ks) ⟨v,t⟩ (ks.length+1) ⟨v,prefixed ks [v.2.1.getD false] t⟩ := by
  induction ks generalizing t with
  | nil =>
    rw [show prefixed [] [v.2.1.getD false] t=t by funext k; simp [prefixed]]
    simpa [pushTo,Op.exec] using Executes.step (Op.load (K:=K) (id : Control Bool → _)) ⟨v,t⟩
  | cons k ks ih =>
    have p := Executes.step (Op.push k (fun (v : Control Bool) => v.2.1.getD false)) ⟨v,t⟩
    have next := ih (List.nodup_cons.mp nodup).2 (Function.update t k (v.2.1.getD false::t k))
    have run := Executes.seq p next
    have eq : prefixed ks [v.2.1.getD false] (Function.update t k (v.2.1.getD false::t k)) =
        prefixed (k::ks) [v.2.1.getD false] t := by
      funext i; by_cases h : i=k
      · subst i; simp [prefixed,(List.nodup_cons.mp nodup).1]
      · simp [prefixed,h,Function.update_of_ne h]
    rw [eq] at run
    rw [show (k::ks).length+1=1+(ks.length+1) by simp; omega]
    exact run

theorem pour_stack_execution [DecidableEq K] (s : K) (ks : List K) (distinct : ks.Nodup) (diff : s∉ks)
    (ts : K → List Bool) (v : Control Bool) :
    Within (pour s ks) ⟨v,ts⟩ ((ts s).length*(ks.length+3)+2)
      ⟨packBit none,Function.update (prefixed ks (ts s).reverse ts) s []⟩ := by
  let data (prefixBits : List Bool) := prefixed ks prefixBits.reverse ts
  have r := fold_stack_execution s packBit (fun v => v.2.1.isSome) (fun _ => rfl) (pushTo ks)
    (ts s) data (ks.length+1) v (by
      intro u bit tail _
      let x := Function.update (data u) s tail
      have run := push_execution ks distinct x (packBit (some bit))
      refine ⟨packBit (some bit),ks.length+1,le_rfl,?_⟩
      have eq : prefixed ks [(packBit (some bit)).2.1.getD false] x=Function.update (data (u++[bit])) s tail := by
        funext k; by_cases h : k=s
        · subst k; simp [prefixed,diff,x]
        · by_cases hk : k∈ks <;> simp [data,prefixed,h,hk,x,Function.update_of_ne h,packBit,List.reverse_append]
      rw [eq] at run; exact run)
  have init : data []=ts := by funext k; simp [data,prefixed]
  rw [init,Function.update_eq_self] at r
  exact r

end BitArithmetic
end HYM072
