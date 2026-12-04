import Formal.PortInterface
namespace HYM072

def portAssignment (L : PortLists) (S : ℕ) (x : Spin (Fin 3)) (a : Spin (PortPins L S)) :
    Spin (Unit ⊕ Fin (2+portNumber L S)) :=
  fun j => Sum.elim x a ((portLabels L S).symm j)

def externalPortCoords (L : PortLists) (S : ℕ) (E : Type*) :
    ((Spin (Fin 3) × E) × Spin (PortPins L S)) ≃ ((Bool × E) × Config (2+portNumber L S)) where
  toFun z := let b := portAssignment L S z.1.1 z.2
             ((b (.inl ()),z.1.2),fun j => b (.inr j))
  invFun z := let b := fun v => Sum.elim (fun _ => z.1.1) z.2 (portLabels L S v)
              ((fun j => b (.inl j),z.1.2),fun j => b (.inr j))
  left_inv := by
    rintro ⟨⟨x,t⟩,a⟩
    have point (v : Fin 3 ⊕ PortPins L S) : Sum.elim (fun _ : Unit => portAssignment L S x a (.inl ()))
        (fun j => portAssignment L S x a (.inr j)) (portLabels L S v) = Sum.elim x a v := by
      have align (z : Unit ⊕ Fin (2+portNumber L S)) : Sum.elim (fun _ : Unit => portAssignment L S x a (.inl ()))
        (fun j => portAssignment L S x a (.inr j)) z = portAssignment L S x a z := by cases z <;> rfl
      rw [align]; simp [portAssignment]
    exact Prod.ext (Prod.ext (funext (fun j => point (.inl j))) rfl) (funext (fun j => point (.inr j)))
  right_inv := by
    rintro ⟨⟨x,t⟩,a⟩
    let f := Sum.elim (fun _ : Unit => x) a
    have point (v : Unit ⊕ Fin (2+portNumber L S)) :
        portAssignment L S (fun j => f (portLabels L S (.inl j))) (fun j => f (portLabels L S (.inr j))) v = f v := by
      unfold portAssignment
      have align (z : Fin 3 ⊕ PortPins L S) : Sum.elim (fun j => f (portLabels L S (.inl j)))
        (fun j => f (portLabels L S (.inr j))) z = f (portLabels L S z) := by cases z <;> rfl
      rw [align,Equiv.apply_symm_apply]
    exact Prod.ext (Prod.ext (point (.inl ())) rfl) (funext (fun j => point (.inr j)))
end HYM072
