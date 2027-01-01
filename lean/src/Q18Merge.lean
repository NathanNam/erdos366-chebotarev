import Q18Graft

namespace Erdos366.Flag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Layer
open scoped Classical
variable {p : Nat.Primes} {E : Type} [Field E] {ι κ : Type} {m : ℕ}
    (τ : ι → Slot p E) (σ : κ → Slot p E) (t : Slot p E)

abbrev Away (τ : ι → Slot p E) (t : Slot p E) := {i // τ i ≠ t}
abbrev rowsAt (τ : ι → Slot p E) (t : Slot p E) (b : ι → Fin m → E) :=
  fun i : Fibre τ t => b i.val

theorem local_independent (b : ι → Fin m → E) (hb : Independent τ b) :
    LinearIndependent E (rowsAt τ t b) := by
  cases isEmpty_or_nonempty (Fibre τ t) with
  | inl h => exact linearIndependent_empty_type
  | inr h =>
    obtain ⟨⟨i,hi⟩⟩ := h
    subst t
    exact hb i

variable (q : ι → ℕ) (r : κ → ℕ) (b : ι → Fin m → E) (c : κ → Fin m → E)
    (o : Away τ t ≃ Away σ t)

/-- Away from the altered slot the data are unchanged up to labels. -/
def SameOutside : Prop :=
  ∀ j : Away τ t, σ (o j).val = τ j.val ∧ r (o j).val = q j.val ∧ c (o j).val = b j.val

theorem join_slots (ho : SameOutside τ σ t q r b c o)
    (e : Fibre τ t ≃ Fibre σ t) (he : ∀ j, localQ σ t r (e j) = localQ τ t q j) :
    ∃ f : ι ≃ κ, σ ∘ f = τ ∧ r ∘ f = q ∧ off τ t b (c ∘ f) ∧
      rowsAt τ t (c ∘ f) = rowsAt σ t c ∘ e := by
  let f := (Equiv.sumCompl (fun i => τ i = t)).symm.trans
    ((Equiv.sumCongr e o).trans (Equiv.sumCompl (fun k => σ k = t)))
  have inside (j : Fibre τ t) : f j.val = (e j).val := by
    simp only [f,Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_pos (p:=fun i => τ i = t) j]
    rfl
  have outside (j : Away τ t) : f j.val = (o j).val := by
    simp only [f,Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_neg (p:=fun i => τ i = t) j]
    rfl
  refine ⟨f,?_,?_,?_,?_⟩
  · funext i
    rw [Function.comp_apply]
    by_cases h : τ i = t
    · rw [inside ⟨i,h⟩,(e ⟨i,h⟩).property,h]
    · rw [outside ⟨i,h⟩]
      exact (ho ⟨i,h⟩).1
  · funext i
    rw [Function.comp_apply]
    by_cases h : τ i = t
    · rw [inside ⟨i,h⟩]
      exact he ⟨i,h⟩
    · rw [outside ⟨i,h⟩]
      exact (ho ⟨i,h⟩).2.1
  · intro i h
    rw [Function.comp_apply,outside ⟨i,h⟩]
    exact (ho ⟨i,h⟩).2.2
  · funext j
    exact congrArg c (inside j)
end
end Erdos366.Flag
