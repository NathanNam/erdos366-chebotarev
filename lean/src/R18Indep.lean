import R18Axes
import Q18Merge

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Layer Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] {ι κ : Type}
    [Fintype ι] [Fintype κ] {m n : ℕ}

/-- Project first to the later coordinates, where the earlier rows vanish.
No restriction on the cross coefficients is needed. -/
theorem triangle_independent (a : ι → Fin m → E) (c : κ → Fin m → E) (b : κ → Fin n → E)
    (ha : LinearIndependent E a) (hb : LinearIndependent E b) :
    LinearIndependent E (triangle a c b) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  rw [Fintype.sum_sum_type] at hg
  have hr : ∀ j, g (Sum.inr j) = 0 := by
    apply Fintype.linearIndependent_iff.mp hb (fun j => g (Sum.inr j))
    funext j
    simpa [Finset.sum_apply,triangle,Fin.append_right] using congrFun hg (Fin.natAdd m j)
  have hl : ∀ i, g (Sum.inl i) = 0 := by
    apply Fintype.linearIndependent_iff.mp ha (fun i => g (Sum.inl i))
    funext i
    simpa [Finset.sum_apply,triangle,Fin.append_left,hr] using congrFun hg (Fin.castAdd n i)
  rintro (i|j)
  · exact hl i
  · exact hr j

theorem independent (τ : ι → Layer.Slot p E) (σ : κ → Layer.Slot p E)
    (a : ι → Fin m → E) (c : κ → Fin m → E) (b : κ → Fin n → E)
    (ha : Independent τ a) (hb : Independent σ b) :
    Independent (Sum.elim τ σ) (triangle a c b) := by
  classical
  intro i
  let t := Sum.elim τ σ i
  let e : Fibre (Sum.elim τ σ) t ≃ Fibre τ t ⊕ Fibre σ t :=
    Equiv.subtypeSum (p := fun h => Sum.elim τ σ h = t)
  have h := triangle_independent (rowsAt τ t a) (rowsAt σ t c) (rowsAt σ t b)
    (local_independent τ t a ha) (local_independent σ t b hb)
  apply (linearIndependent_equiv e.symm).mp
  convert h using 1
  funext j
  cases j <;> rfl

end
end Erdos366.Split
