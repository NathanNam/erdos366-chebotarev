import OwnBase

/-! The elementary row change is supported on incoming rows that
are still active at each output's order. -/
namespace Global366.SlotEnergy.Component.Splice.Own
open Matrix Chain Volume Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I : Type} [DecidableEq I] (K : Type) [Field K] (s : I → Prop)

theorem support (up : Bool) (a b : I → ℕ)
    (off : ∀ i, ¬s i → b i = a i) (h : ∀ i, if up then a i ≤ b i else b i ≤ a i)
    (i j : Both s) (hij : q s a b j < o s a b i) :
    C K s up i j = 0 := by
  rcases i with i|i <;> rcases j with j|j
  · change a j < b i at hij
    by_cases he : i = j
    · subst j
      have hs : s i := Classical.byContradiction fun hf => hij.ne (off i hf).symm
      cases hu : up
      · have hx := h i
        simp [hu] at hx
        exact (not_lt_of_ge hx hij).elim
      · simp [C,D,hs]
    · cases up <;> simp [C,D,he]
  · change b j.val < b i at hij
    have he := ne_of_apply_ne b hij.ne.symm
    cases up <;> simp [C,P,he]
  · change a j < a i.val at hij
    have he := ne_of_apply_ne a hij.ne
    cases up <;> simp [C,P,he]
  · change b j.val < a i.val at hij
    cases hu : up
    · simp [C]
    · have he : i ≠ j := by
        rintro rfl
        have hx := h i.val
        simp [hu] at hx
        exact not_lt_of_ge hx hij
      simp [C,he]

end
end Global366.SlotEnergy.Component.Splice.Own
open Global366.SlotEnergy.Component.Splice.Own
#print axioms support
