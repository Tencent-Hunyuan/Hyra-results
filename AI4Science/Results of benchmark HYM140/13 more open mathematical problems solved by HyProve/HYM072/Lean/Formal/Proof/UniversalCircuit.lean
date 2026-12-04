import Formal.UniversalCircuit
import Formal.Proof.ControlledCircuit
import Mathlib.Tactic
namespace HYM072
namespace Circuit

theorem instruction_set_exact (W : ℕ) (g : Gate) : g∈instructionSet W ↔ g.Valid ∧ g.width≤W := by
  have cand : g∈gateCandidates W ↔ g.width≤W := by
    cases g <;> simp [gateCandidates,List.mem_flatMap,Gate.width,Nat.succ_le_iff] <;> omega
  simp [instructionSet,cand,and_comm]

theorem instruction_set_size (W : ℕ) : (instructionSet W).length≤W+W^2+W^3 := by
  unfold instructionSet
  apply List.Sublist.length_le (List.dedup_sublist _) |>.trans
  apply List.length_filter_le .. |>.trans
  simp [gateCandidates,List.length_flatMap,List.map_const',pow_succ,Nat.add_assoc,Nat.mul_assoc]

private theorem inside_wire (g : Gate) (i : ℕ) (h : g.Uses i) : i<g.width := by
  cases g <;> simp_all [Gate.Uses,Gate.width] <;> omega
private theorem act_above {g : Gate} {W : ℕ} (h : g.width≤W) (s : State) (i : ℕ) (hi : W ≤ i) :
    g.act s i=s i := by
  have ht := inside_wire g g.target (by cases g <;> simp [Gate.Uses,Gate.target])
  simp [Gate.act,show i≠g.target by omega]

private theorem slot_exec (W base : ℕ) (gs : List Gate) (pick : Option Gate) (s : State)
    (high : W<base) (clean : s W=false)
    (members : ∀ g∈gs,g.Valid ∧ g.width≤W) (nodup : gs.Nodup)
    (select : ∀ i : Fin gs.length,s (base+i.val)=decide (pick=some (gs.get i))) :
    run (instructionSlot W base gs) s=(if let some g := pick then if g∈gs then g.act s else s else s) := by
  induction gs generalizing s base with
  | nil => cases pick <;> simp [instructionSlot,run]
  | cons g gs ih =>
    obtain ⟨gv,gw⟩ := members g (by simp)
    have hh := controlled_gate g base W (by omega) gv (fun h => by have := inside_wire g base h; omega)
      (fun h => by have := inside_wire g W h; omega) s clean
    have control : s base=decide (pick=some g) := by simpa using select ⟨0,by simp⟩
    have rest (i : Fin gs.length) : s (base+1+i.val)=decide (pick=some (gs.get i)) := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using select i.succ
    have nd := List.nodup_cons.mp nodup
    have mem := fun h (hm : h∈gs) => members h (List.mem_cons_of_mem _ hm)
    rw [instructionSlot,program_append,hh.1,control]
    by_cases eq : pick=some g
    · subst pick; simp only [decide_true,ite_true,Bool.true_eq]
      rw [ih _ _ (by omega) ((act_above gw s W le_rfl).trans clean) mem nd.2 (fun i => by
        rw [act_above gw s _ (by omega)]; exact rest i)]
      simp [nd.1]
    · simp only [eq,decide_false,Bool.false_eq_true,ite_false]
      rw [ih _ _ (by omega) clean mem nd.2 rest]
      cases pick with
      | none => rfl
      | some x => have ne : x≠g := by simpa using eq
                  simp [ne]

private theorem slot_resources (W base : ℕ) (gs : List Gate) (high : W<base)
    (members : ∀ g∈gs,g.Valid ∧ g.width≤W) :
    (instructionSlot W base gs).length≤3*gs.length ∧
    ∀ h∈instructionSlot W base gs,h.Valid ∧ h.width≤base+gs.length := by
  induction gs generalizing base with
  | nil => simp [instructionSlot]
  | cons g gs ih =>
    obtain ⟨gv,gw⟩ := members g (by simp)
    have next := ih (base+1) (by omega) (fun h hm => members h (List.mem_cons_of_mem _ hm))
    have hg := controlled_gate g base W (by omega) gv (fun h => by have := inside_wire g base h; omega)
      (fun h => by have := inside_wire g W h; omega) (fun _ => false) rfl
    constructor
    · simp only [instructionSlot,List.length_append,List.length_cons]; omega
    · intro h hh; rcases List.mem_append.mp hh with head|tail
      · refine ⟨hg.2.1 h head,?_⟩
        cases g with
        | flip t => simp only [Gate.control,List.mem_singleton] at head; subst h; simp_all [Gate.width]; omega
        | controlled u t => simp only [Gate.control,List.mem_singleton] at head; subst h; simp_all [Gate.width]; omega
        | toffoli u v t =>
          simp only [Gate.control,List.mem_cons,List.not_mem_nil,or_false] at head
          rcases head with rfl|rfl|rfl <;> simp_all [Gate.width] <;> omega
      · have val := next.2 h tail
        exact ⟨val.1,by simp only [List.length_cons]; omega⟩

private theorem schedule (W k t : ℕ) (p : List Gate) (s : State) (length : p.length≤k)
    (valid : ∀ g∈p,g.Valid ∧ g.width≤W) (clean : s W=false)
    (mask : ∀ j, j<k → ∀ i : Fin (instructionSet W).length,
      s (W+1+(t+j)*(instructionSet W).length+i.val)=decide (p[j]?=some ((instructionSet W).get i))) :
    run (universalSteps W t k) s=run p s := by
  let alphabet := instructionSet W
  have mem := fun g => (instruction_set_exact W g).mp
  have nd := List.nodup_dedup ((gateCandidates W).filter (fun g => decide g.Valid))
  induction k generalizing t p s with
  | zero => have empty : p=[] := List.length_eq_zero_iff.mp (by omega); simp [empty,universalSteps,run]
  | succ k ih =>
    let base := W+1+t*alphabet.length
    have sh (j : ℕ) (hj : j<k) (i : Fin alphabet.length) : s (W+1+(t+1+j)*alphabet.length+i.val)=
        decide (p[j+1]?=some (alphabet.get i)) := by
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using mask (j+1) (by omega) i
    have row := slot_exec W base alphabet p[0]? s (by unfold base; omega) clean mem nd (fun i => by simpa [base,alphabet] using mask 0 (by omega) i)
    rw [universalSteps,program_append,row]
    cases p with
    | nil =>
      simp only [List.getElem?_nil,reduceDIte,run] at *
      apply ih (t+1) [] s (by simp) (by simp) clean
      intro j hj i; simpa using sh j hj i
    | cons g gs =>
      have gw := valid g List.mem_cons_self
      have present := (instruction_set_exact W g).mpr gw
      simp only [List.getElem?_cons_zero,show g∈alphabet from present,ite_true,run]
      refine ih (t+1) gs (g.act s) (by simpa using length) (fun v h => valid v (List.mem_cons_of_mem _ h))
        ((act_above gw.2 s W le_rfl).trans clean) ?_
      intro j hj i; rw [act_above gw.2 _ _ (by omega)]
      exact sh j hj i

theorem universal_mask_execution (W T : ℕ) (p : List Gate) (length : p.length≤T)
    (valid : ∀ g∈p,g.Valid ∧ g.width≤W) (s : State) (clean : s W=false)
    (mask : ∀ j, j<T → ∀ i : Fin (instructionSet W).length,
      s (W+1+j*(instructionSet W).length+i.val)=decide (p[j]?=some ((instructionSet W).get i))) :
    run (universalSteps W 0 T) s=run p s := by
  apply schedule W T 0 p _ length valid clean
  simpa using mask

theorem universal_circuit_execution (W T : ℕ) (p : List Gate) (length : p.length≤T)
    (valid : ∀ g∈p,g.Valid ∧ g.width≤W) (s : State) :
    run (universalSteps W 0 T) (interpreterInput W p s)=run p (interpreterInput W p s) := by
  apply schedule W T 0 p _ length valid (by simp [interpreterInput])
  intro j _ i; let L := (instructionSet W).length
  have hi : i.val<L := i.isLt
  have pos : 0<L := by omega
  have div : (j*L+i.val)/L=j := by rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt hi,Nat.zero_add]
  have mod : (j*L+i.val)%L=i.val := by simp [Nat.add_mod,Nat.mod_eq_of_lt hi]
  have gt : W<W+1+(0+j)*L+i.val := by omega
  change interpreterInput W p s (W+1+(0+j)*L+i.val)=_
  unfold interpreterInput
  rw [if_neg (by omega),if_neg (by omega)]
  change (match p[(W+1+(0+j)*L+i.val-(W+1))/L]?,(instructionSet W)[(W+1+(0+j)*L+i.val-(W+1))%L]? with
          | some a,some b => decide (a=b)
          | _,_ => false)=_
  rw [show W+1+(0+j)*L+i.val-(W+1)=j*L+i.val by rw [Nat.zero_add]; omega,div,mod,List.getElem?_eq_getElem i.isLt]
  cases p[j]? <;> simp [List.get_eq_getElem]


theorem universal_circuit_resources (W T : ℕ) :
    (universalSteps W 0 T).length≤3*T*(W+W^2+W^3) ∧
    ∀ g∈universalSteps W 0 T,g.Valid ∧ g.width≤W+1+T*(W+W^2+W^3) := by
  let L := (instructionSet W).length
  have full (t k : ℕ) : (universalSteps W t k).length≤3*k*L ∧
      ∀ g∈universalSteps W t k,g.Valid ∧ g.width≤W+1+(t+k)*L := by
    induction k generalizing t with
    | zero => simp [universalSteps]
    | succ k ih =>
      have slot := slot_resources W (W+1+t*L) (instructionSet W) (by omega) (fun g => (instruction_set_exact W g).mp)
      have tail := ih (t+1)
      refine ⟨?_,?_⟩
      · rw [universalSteps,List.length_append]
        have a : (instructionSlot W (W+1+t*L) (instructionSet W)).length≤3*L := slot.1
        nlinarith only [a,tail.1]
      · intro g hg; rcases List.mem_append.mp hg with left|right
        · obtain ⟨v,b⟩ := slot.2 g left; refine ⟨v,?_⟩
          change g.width≤W+1+t*L+L at b
          nlinarith only [b,Nat.zero_le (k*L)]
        · simpa only [Nat.add_assoc,Nat.add_comm 1 k] using tail.2 g right
  have all := full 0 T
  have le := instruction_set_size W
  exact ⟨all.1.trans (Nat.mul_le_mul_left _ le),fun g hg => ⟨(all.2 g hg).1,
    ((all.2 g hg).2.trans (by simp only [Nat.zero_add]; gcongr))⟩⟩

theorem interpreter_registers (W T : ℕ) (p : List Gate) (length : p.length≤T)
    (valid : ∀ g∈p,g.Valid ∧ g.width≤W) (s : State) :
    let initial := interpreterInput W p s
    let out := run (universalSteps W 0 T) initial
    (∀ i, i<W → out i=run p s i) ∧ (∀ i, W ≤ i → out i=initial i) := by
  have inside (gs : List Gate) (h : ∀ g∈gs,g.width≤W) (a b : State)
      (eq : ∀ i, i<W → a i=b i) : ∀ i, i<W → run gs a i=run gs b i := by
    induction gs generalizing a b with
    | nil => exact eq
    | cons g gs ih =>
      apply ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      intro i hi
      have gw := h g (by simp)
      have trigger : g.trigger a=g.trigger b := by
        cases g with
        | flip => rfl
        | controlled u t => exact eq u (by simp [Gate.width] at gw; omega)
        | toffoli u v t =>
          simp only [Gate.trigger]; rw [eq u (by simp [Gate.width] at gw; omega),eq v (by simp [Gate.width] at gw; omega)]
      simp [Gate.act,eq i hi,trigger]
  have outside (gs : List Gate) (h : ∀ g∈gs,g.width≤W) (a : State) (i : ℕ) (hi : W ≤ i) : run gs a i=a i := by
    induction gs generalizing a with
    | nil => rfl
    | cons g gs ih => exact (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) _).trans (act_above (h g (by simp)) a i hi)
  dsimp only; rw [universal_circuit_execution _ _ _ length valid]
  exact ⟨inside p (fun g hm => (valid g hm).2) _ s (fun i hi => by simp [interpreterInput,hi]),
    fun i hi => outside p (fun g hm => (valid g hm).2) _ i hi⟩
end Circuit
end HYM072
