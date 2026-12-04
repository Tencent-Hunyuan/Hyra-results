import Formal.MultiplexVerifier

namespace HYM072

theorem multiplex_average {S W C : Type} [Fintype S] [DecidableEq S] [Nonempty S] [DecidableEq W]
    [Fintype C] [DecidableEq C] [Nonempty C] (p : S→Bool × (W×C)→Bool × (W×C)) (x y : W) :
    acceptanceEntry (multiplex p) x y=(∑ i : S, acceptanceEntry (p i) x y)/Fintype.card S := by
  sorry


theorem pair_program_compression {V : Type} [Fintype V] [DecidableEq V] (u v : V) (ne : u≠v)
    {D : ℕ} (g : Bool×(Fin 4×Fin D) → Bool×(Fin 4×Fin D)) (x y : Spin V) :
    let E := edgeCoordinates u v ne
    acceptanceEntry (onPair u v ne g) x y =
      if (E x).2=(E y).2 then acceptanceEntry g (pairLabelsEquiv (E x).1) (pairLabelsEquiv (E y).1) else 0 := by
  sorry

end HYM072
