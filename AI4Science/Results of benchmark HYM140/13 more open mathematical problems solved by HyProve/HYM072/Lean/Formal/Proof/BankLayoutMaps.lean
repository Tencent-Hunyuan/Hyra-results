import Formal.BankLayoutMaps
import Formal.Proof.RelabelMaps
import Formal.Proof.CoinGateMaps
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A B : Format} {n R l : A.Val→ℕ}

theorem layout_pull (b : BankLayout A n R l) {f : B.Val→A.Val} (F : Maps B A f) :
    BankLayout B (n ∘ f) (R ∘ f) (l ∘ f) := by
  have sn := small_comp F b.smallWitness
  have sr := small_comp F b.smallCoins
  have sl := small_comp F b.smallSelectors
  exact ⟨compose F b.witness,compose F b.coins,compose F b.selectors,sn,sr,sl⟩

theorem bank_addresses (n R l : ℕ) :
    (∀ i : Fin n,address (l:=l) (R:=R) (.inl i)=i.val) ∧
    (∀ i : Fin R,address (n:=n) (l:=l) (.inr (.inl i))=n+i.val) ∧
    (∀ i : Fin l,address (n:=n) (R:=R) (.inr (.inr (.inl i)))=n+R+i.val) ∧
    (∀ i : Fin 1,address (n:=n) (R:=R) (l:=l) (.inr (.inr (.inr i)))=n+R+l) := by
  simp [address,bankNumbering,finSumFinEquiv,Fin.natAdd,add_assoc]

private theorem local_addr (e : WitnessPair (Fin n')) (R' l' : ℕ) (i : Fin (R'+3)) :
    address (localWire e R' l' i)=addr n' R' l' e.first.val e.second.val i.val := by
  have ⟨a,b,c,d⟩ := bank_addresses n' R' l'
  simp only [localWire,addr]; split_ifs <;> simp_all

private theorem index_lt (n R u k : ℕ) : localIndex n R u k<R+3 := by
  unfold localIndex; split_ifs <;> omega

theorem branch_address_formula {n R l : ℕ} (e : WitnessPair (Fin n)) (T : CoinTable (2^R)) (j : BankWire n R l) :
    (branchWire e T j).relabel address =
    if affected n R l e.first.val e.second.val (address j) then
      (T.gateBit ⟨localIndex n R e.first.val (address j),by unfold localIndex; split_ifs <;> omega⟩).relabel
        (fun i => addr n R l e.first.val e.second.val i.val)
    else .input (address j) := by
  have ⟨a,b,c,d⟩ := bank_addresses n R l
  have re (i : Fin (R+3)) : ((T.gateBit i).relabel (localWire e R l)).relabel address=
      (T.gateBit i).relabel (fun z => addr n R l e.first.val e.second.val z.val) := by
    rw [twice_relabel]; congr 1; funext k; exact local_addr .. 
  rcases j with j|(j|(j|j))
  · by_cases u : j=e.first <;> by_cases v : j=e.second <;>
      simp [branchWire,affected,localIndex,a,j.isLt,u,v,e.distinct,e.distinct.symm,←Fin.ext_iff,re,rowWire,Expr.relabel]
  · have s : ¬n+j.val<n := by omega
    have t : n+j.val<n+R := by omega
    simp [branchWire,b,affected,localIndex,s,t,re,coinWire]
  · have s : ¬n+R+j.val<n := by omega
    have t : ¬n+R+j.val<n+R := by omega
    have h : ¬n+R+l≤n+R+j.val := by omega
    simp [branchWire,c,affected,localIndex,s,t,h,Expr.relabel]
  · have s : ¬n+R+l<n := by omega
    have t : ¬n+R+l<n+R := by omega
    simp [branchWire,d,affected,localIndex,s,t,re,outputWire]

theorem branch_wire_generated (b : BankLayout A n R l) {T : (x : A.Val)→CoinTable (2^(R x))}
    (access : TableAccess A R T) (e : (x : A.Val)→WitnessPair (Fin (n x)))
    (U : Maps A natural (fun x => (e x).first.val)) (V : Maps A natural (fun x => (e x).second.val))
    (j : (x : A.Val)→BankWire (n x) (R x) (l x)) (J : Maps A natural (fun x => address (j x))) :
    Generated A (fun x => (branchWire (e x) (T x) (j x)).relabel address) := by
  let k := fun x => address (j x)
  let idx : (x : A.Val)→Fin (R x+3) := fun x => ⟨localIndex (n x) (R x) (e x).first.val (k x),index_lt ..⟩
  have N := b.witness; have C := b.coins; have L := b.selectors
  have nc := add_map N C
  have endw := add_map nc L
  have cap := small_add (small_add b.smallWitness b.smallCoins) b.smallSelectors
  have tag := less J N
  have hit := eq_map J U
  have wi := choose hit (add_map C (constant A natural 1)) C
  have live := less J nc
  have localCode := choose tag wi (choose live (sub_map J N) (add_map C (constant A natural 2)))
  have idxMap : Maps A natural (fun x => (idx x).val) := by simpa only [idx,k,localIndex,decide_eq_true_eq] using localCode
  have generated := coin_gate_bit_map access idx idxMap
  let S := A.pair natural
  have x := first A natural; have i := second A natural
  have coin := compose x C
  have addrMap := choose (less i coin) (add_map (compose x N) i)
    (choose (eq_map i coin) (compose x V) (choose (eq_map i (add_map coin (constant S natural 1))) (compose x U) (compose x endw)))
  have route : Maps S natural (fun p => addr (n p.1) (R p.1) (l p.1) (e p.1).first.val (e p.1).second.val p.2) := by
    simpa only [addr,decide_eq_true_eq,Function.comp_def] using addrMap
  have renamed := relabel_generated generated route cap (by
    intro x i; dsimp only; unfold addr; have := (e x).first.isLt; have := (e x).second.isLt; split_ifs <;> omega)
  have orig := input_expr J (small_dom cap (fun x => by have := (bankNumbering _ _ _ (j x)).isLt; unfold address; omega))
  have aw := choose hit (constant A bit true) (eq_map J V)
  have ar := choose live (constant A bit true) (compose (less J endw) not_bit)
  have use := choose tag aw ar
  have result := choose_expr use renamed orig
  convert result using 1
  funext x
  rw [branch_address_formula]
  simp [affected,Function.comp_def,twice_relabel,idx,k] <;> split_ifs <;> simp_all <;> omega
end HYM072.PortableFormula
