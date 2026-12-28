/- Non-vacuity check: the frozen hypotheses are satisfiable on a toy instance, and the chain
yields a real bound. Toy: one detector, one logical, two columns, both hitting the detector and the
logical; the only logical is {0,1}, so d = 2 > 1. -/
import CDCert.Transfer

open Matrix

namespace CDCert

def toy : Mat := ⟨1, 1, 2, fun _ _ => 1, fun _ _ => 1⟩

theorem toy_syn (r : Fin toy.n) : toy.H *ᵥ ind {r} ≠ 0 := by
  intro h
  have := congrFun h ⟨0, by decide⟩
  rw [mulVec_ind, Finset.sum_singleton] at this
  simp [toy] at this

theorem toy_chunk (r : Fin toy.n) : ∃ t, toy.chunkOK false 1 (fun c => c.val) r t :=
  ⟨.budget, ⟨by decide, by decide, Or.inl (toy_syn r)⟩, toy_syn r, rfl⟩

theorem toy_bound : toy.DistGt 1 :=
  stmt_orbitCover toy 1 (fun c => c.val) [⟨0, by decide⟩, ⟨1, by decide⟩] [Equiv.refl _]
    (by intro g hg; simp at hg; subst hg; intro x hx; simpa using hx)
    (by intro g hg c; simp at hg; subst hg; rfl)
    (by intro c; refine ⟨Equiv.refl _, by simp, ?_⟩; obtain ⟨v, hv⟩ := c; have hv' : v < 2 := hv; interval_cases v <;> simp)
    (by intro r _; exact toy_chunk r)

end CDCert
