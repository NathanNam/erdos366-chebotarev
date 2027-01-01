import DB12Pool

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical

/-- Assign phases on the active subset. The candidate and all unused
slots have phase zero. In particular no injection on ℝ × ℝ is required. -/
theorem assign {ι : Type} {H : ℕ} {T : ℝ} (ht : 0 < T)
    (A : Set ι) (a : ι → Fin H) (d : ι → ℝ)
    (inj : Set.InjOn a A)
    (bounds : ∀ b ∈ A, 0 ≤ d b ∧ d b < T) :
    ∃ x : Fin H → ℝ, (∀ u, 0 ≤ x u ∧ x u < T) ∧
      (∀ b ∈ A, x (a b) = d b) ∧ (∀ u, (∀ b ∈ A, a b ≠ u) → x u = 0) := by
  let x := fun u => if h : ∃ b ∈ A, a b = u then d h.choose else 0
  have unused : ∀ u, (∀ b ∈ A, a b ≠ u) → x u = 0 := by
    intro u hu
    exact dite_eq_right (fun ⟨b,hb,eq⟩ => hu b hb eq)
  refine ⟨x,?_,?_,unused⟩
  · intro u
    by_cases h : ∃ b ∈ A, a b = u
    · rw [show x u = d h.choose from dite_eq_left h]
      exact bounds _ h.choose_spec.1
    · rw [show x u = 0 from dite_eq_right h]
      exact ⟨le_rfl,ht⟩
  · intro b hb
    have h : ∃ t ∈ A, a t = a b := ⟨b,hb,rfl⟩
    rw [show x (a b) = d h.choose from dite_eq_left h]
    exact congrArg d (inj h.choose_spec.1 hb h.choose_spec.2)

end
end Erdos366.CommonCuts
