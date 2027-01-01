import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Option
import Mathlib.SetTheory.Cardinal.Finite

namespace Erdos366.Prices.Interp

set_option autoImplicit false

/-- The exact exponent simplex, including zero variables and degree zero.
Introduce a slack variable at `none`, then forget its uniquely determined value. -/
theorem exponent_simplex (ν : Type) [Finite ν] (m : ℕ) :
    ∃ D : Finset (ν →₀ ℕ), D.card = Nat.choose (m + Nat.card ν) (Nat.card ν) ∧
      ∀ e : ν →₀ ℕ, e ∈ D ↔ e.degree ≤ m := by
  classical
  let := Fintype.ofFinite ν
  let S := (Finset.univ : Finset (Option ν)).finsuppAntidiag m
  have spec (f : Option ν →₀ ℕ) : f ∈ S ↔ f none + f.some.degree = m := by
    rw [Finsupp.degree_eq_sum]
    simp only [S, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true,
      Fintype.sum_option, Finsupp.some_apply]
  have inj : Set.InjOn Finsupp.some (S : Set (Option ν →₀ ℕ)) := by
    intro a ha b hb h
    have ea := (spec a).mp ha
    have eb := (spec b).mp hb
    rw [h] at ea
    have he := Nat.add_right_cancel (ea.trans eb.symm)
    exact (Finsupp.optionElim_some a).symm.trans (by rw [he, h, Finsupp.optionElim_some])
  refine ⟨S.image Finsupp.some, ?_, fun e => ?_⟩
  · rw [Finset.card_image_of_injOn inj, Nat.card_eq_fintype_card]
    unfold S
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_option,
      show Fintype.card ν + 1 + m - 1 = m + Fintype.card ν by omega, Nat.choose_symm_add]
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (Nat.le_add_left _ _).trans_eq ((spec f).mp hf)
    · intro h
      refine ⟨e.optionElim (m - e.degree), (spec _).mpr ?_, Finsupp.some_optionElim _ _⟩
      rw [Finsupp.optionElim_apply_none, Finsupp.some_optionElim, Nat.sub_add_cancel h]

theorem exponent_box (ν : Type) [Finite ν] (m : ℕ) :
    ∃ D : Finset (ν →₀ ℕ), D.card = Nat.choose (m + Nat.card ν) (Nat.card ν) ∧
      ∀ e : ν →₀ ℕ, e.degree ≤ m → e ∈ D := by
  obtain ⟨D,hD,hs⟩ := exponent_simplex ν m
  exact ⟨D,hD,fun e => (hs e).mpr⟩

end Erdos366.Prices.Interp
