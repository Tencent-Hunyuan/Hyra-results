import Formal.BoundedFamily
import Formal.Proof.MapAlgebra
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Polynomial
open FramedMachine (frame)
variable {A B : Format}
theorem small_const (A : Format) (n : ℕ) : Small A (fun _ => n) := ⟨C n,by simp⟩
theorem small_dom {f g : A.Val→ℕ} (G : Small A g) (h : ∀ x,f x≤g x) : Small A f := by
  obtain ⟨P,p⟩ := G; exact ⟨P,fun x => (h x).trans (p x)⟩
theorem small_add {f g : A.Val→ℕ} (F : Small A f) (G : Small A g) : Small A (fun x => f x+g x) := by
  obtain ⟨P,p⟩ := F; obtain ⟨Q,q⟩ := G
  exact ⟨P+Q,fun x => by simpa using Nat.add_le_add (p x) (q x)⟩
theorem small_mul {f g : A.Val→ℕ} (F : Small A f) (G : Small A g) : Small A (fun x => f x*g x) := by
  obtain ⟨P,p⟩ := F; obtain ⟨Q,q⟩ := G
  exact ⟨P*Q,fun x => by simpa using Nat.mul_le_mul (p x) (q x)⟩
theorem small_bits {f : A.Val→B.Val} (F : Maps A B f) : Small A (fun x => (B.bits (f x)).length) := map_output_length F
theorem small_comp {f : A.Val→B.Val} {g : B.Val→ℕ} (F : Maps A B f) (G : Small B g) : Small A (fun x => g (f x)) := by
  obtain ⟨P,p⟩ := small_bits F; obtain ⟨Q,q⟩ := G
  exact ⟨Q.comp P,fun x => (q _).trans (by simpa using nat_poly_mono Q (p x))⟩

/-- Specializing a uniform size bound to polynomially many binary indices. -/
theorem bounded_indices {f : (A.pair natural).Val→ℕ} {n : A.Val→ℕ} (F : Small (A.pair natural) f) (N : Small A n) :
    ∃ D : ℕ[X],∀ x j,j≤n x→f (x,j)≤D.eval (A.bits x).length := by
  obtain ⟨P,p⟩ := F; obtain ⟨Q,q⟩ := N
  refine ⟨P.comp (2*X+1+(2*(Q+1)+1)),?_⟩
  intro x j hj
  apply (p (x,j)).trans; rw [eval_comp]; apply nat_poly_mono
  change (frame (A.bits x) (Encoding.uint j)).length≤_
  simp only [frame_length,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
  have := crude_uint_size j; have := q x; omega

theorem family_recursion (A B : Format) (n : A.Val→ℕ) (N : Maps A natural n) (small : Small A n)
    (v : A.Val→ℕ→B.Val) (base : Maps A B (fun x => v x 0))
    (f : ((A.pair natural).pair B).Val→B.Val) (F : Maps ((A.pair natural).pair B) B f)
    (next : ∀ x i,i≤n x → f ((x,i),v x i)=v x (i+1))
    (width : ∃ D : ℕ[X],∀ x i,i≤n x→(B.bits (v x i)).length≤D.eval (A.bits x).length) :
    Maps A B (fun x => v x (n x)) := by
  let S := familyState A B
  let s := familyAt A B v
  let advance := fun z : S.Val => (z.1,z.2.1+1,z.2.2.2,f ((z.1,z.2.1),z.2.2.2))
  have init : Maps A S (fun x => s x 0) := pair (identity A) (pair (constant A natural 0) (pair base base))
  have orig := first A (natural.pair (B.pair B))
  have rem := second A (natural.pair (B.pair B))
  have i := left_map rem
  have now := right_map (right_map rem)
  have step : Maps S S advance := pair orig (pair (add_map i (constant S natural 1)) (pair now (compose (pair (pair orig i) now) F)))
  have same (x j) (h : j≤n x) : advance (s x j)=s x (j+1) := by simp [s,familyAt,advance,next x j h]
  obtain ⟨P,p⟩ := small; obtain ⟨D,d⟩ := width
  let Q : ℕ[X] := 2*X+1+(2*(2*(P+1)+1)+1+(2*D+1+D))
  have sizes (x j) (hj : j≤n x) : (S.bits (s x j)).length≤Q.eval (A.bits x).length := by
    have now := d x j hj; have prev := d x (j-1) (by omega); have size := p x; have dig := crude_uint_size j
    change (frame (A.bits x) (frame (Encoding.uint j) (frame (B.bits (v x (j-1))) (B.bits (v x j))))).length≤_
    simp only [Q,frame_length,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]; omega
  have pad (x) : (A.bits x).length≤(S.bits (s x 0)).length := by
    change _≤(frame (A.bits x) _).length; rw [frame_length]; omega
  have r := initial_iteration A S s init n N advance step same P Q pad p sizes
  have ret := compose r (left_map (right_map rem))
  simpa only [s,familyAt,Function.comp_apply,Function.comp_def,Nat.add_sub_cancel] using ret
end HYM072.PolynomialMaps
