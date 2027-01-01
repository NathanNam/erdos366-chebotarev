import V57DenseCore
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic.NormNum

namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false

open NumberField

variable {K : Type} [Field K] [NumberField K] (w : FinitePlace K) (σ : K →+* ℂ)

/-- The ring of coefficients integral at the specified finite place. -/
def atPlace : Subring K where
  carrier := {x | w x ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact (w.add_le x y).trans (max_le hx hy)
  mul_mem' := by
    intro x y hx hy
    change w (x*y) ≤ 1
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hx (w.val.nonneg y)).trans ((one_mul _).le.trans hy)
  neg_mem' := by
    intro x hx
    change w (-x) ≤ 1
    rwa [map_neg_eq_map]

theorem atPlace_iff (x : K) : x ∈ atPlace w ↔ w x ≤ 1 := Iff.rfl

/-- The ultrametric inequality for 3 - 2 ensures at least one available
denominator. No need to identify the rational prime below the place. -/
theorem place_denominator :
    ∃ q : ℕ, 1 < q ∧ ∃ u, (σ.comp (atPlace w).subtype) u = (q : ℂ)⁻¹ := by
  have h : 1 ≤ max (w 3) (w 2) := by
    have h := w.add_le 3 (-2)
    rwa [map_neg_eq_map,show (3 : K) + -2 = 1 by norm_num,map_one] at h
  obtain ⟨q,hq,hu⟩ : ∃ q : ℕ, 1 < q ∧ 1 ≤ w q := by
    rcases le_max_iff.mp h with h | h
    · exact ⟨3, by decide, by simpa using h⟩
    exact ⟨2, by decide, by simpa using h⟩
  have hm : (q : K)⁻¹ ∈ atPlace w := by
    rw [atPlace_iff,map_inv₀]
    exact inv_le_one_of_one_le₀ hu
  refine ⟨q,hq,⟨_,hm⟩,?_⟩
  change σ (q : K)⁻¹ = (q : ℂ)⁻¹
  rw [map_inv₀,map_natCast]

/-- A nonreal element or its inverse belongs to the local ring. -/
theorem place_nonreal (hs : ¬ ComplexEmbedding.IsReal σ) :
    ∃ a, ((σ.comp (atPlace w).subtype) a).im ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x, (σ x).im ≠ 0 := by
    by_contra! h
    apply hs
    rw [ComplexEmbedding.isReal_iff]
    ext x
    rw [ComplexEmbedding.conjugate_coe_eq,Complex.conj_eq_iff_im]
    exact h x
  rcases le_total (w x) 1 with h | h
  · exact ⟨⟨x,h⟩,hx⟩
  have hm : x⁻¹ ∈ atPlace w := by
    rw [atPlace_iff,map_inv₀]
    exact inv_le_one_of_one_le₀ h
  refine ⟨⟨_,hm⟩,?_⟩
  have hne : σ x ≠ 0 := fun h0 => hx (by rw [h0,Complex.zero_im])
  change (σ x⁻¹).im ≠ 0
  rw [map_inv₀,Complex.inv_im]
  exact div_ne_zero (neg_ne_zero.mpr hx) (Complex.normSq_pos.mpr hne).ne'

theorem place_dense (hs : ¬ ComplexEmbedding.IsReal σ) :
    DenseRange (σ.comp (atPlace w).subtype) := by
  obtain ⟨_,hq,hu⟩ := place_denominator w σ
  exact coefficient_dense _ hq hu (place_nonreal w σ hs)

/-- Density at the prescribed simulation place, for the actual coefficient
field of Spectral 4339–4348. -/
theorem integral_dense [IsTotallyComplex K] :
    DenseRange (σ.comp (atPlace w).subtype) :=
  place_dense w σ (IsTotallyComplex.complexEmbedding_not_isReal σ)

end
end Erdos366.Phase
