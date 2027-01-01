import E57Closed
namespace Erdos366.Edge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Phase Erdos366.Change Erdos366.Noise
open scoped Matrix.Norms.L2Operator
variable {ι n R : Type} [Fintype n] [DecidableEq n] [CommRing R]

variable [Fintype ι]
variable (ρ : ι → ℝ) (e : n → ι) (l : n → ℝ)
variable {σ : R →+* ℂ} (hd : DenseRange σ)
variable [CompactSpace (↥(disk ρ))]
variable {U L : Matrix n n ℂ}
variable (hu : ∀ k r, U k r ≠ 0 → l k ≤ l r)
  (hl : ∀ t i, L t i ≠ 0 → l i ≤ l t)


def scale (r : n) : ℂ := (Real.exp (ρ (e r)) : ℂ)⁻¹

omit [Fintype n] [CompactSpace (↥(disk ρ))] in
theorem rotation (z : ι → ℂ) :
    rotateRow ρ e z = diagonal (fun r => scale ρ e r * z (e r)) := rfl

omit [CompactSpace (↥(disk ρ))] in
theorem delete_linear (z : ι → ℂ) (k i : n) :
    (U * rotateRow ρ e z * L - diagonal (z ∘ e)) k i =
      ∑ r, (U k r * scale ρ e r * L r i - if k = i ∧ i = r then 1 else 0) * z (e r) := by
  rw [Matrix.sub_apply,Matrix.mul_apply,rotation]
  simp only [Matrix.mul_diagonal,sub_mul,Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro r _
    ring
  by_cases h : k = i
  · subst k
    simp [ite_mul]
  simp [h]

include hu hl hd in
/-- Remove the exact diagonal before any approximation over the smaller ring. -/
theorem near_linear (hi : Function.Injective l)
    (hdiag : ∀ i, U i i * scale ρ e i * L i i = 1) (k i : n) :
    Near (disk ρ) σ (Trans e l k i)
      (fun z => (U * rotateRow ρ e z.val * L - diagonal (z.val ∘ e)) k i) := by
  simp only [delete_linear]
  apply near_sum
  intro r
  by_cases h : k = i ∧ i = r
  · obtain ⟨rfl,rfl⟩ := h
    simp only [hdiag,and_self,ite_true,sub_self,zero_mul]
    exact near_zero
  simp only [h,ite_false,sub_zero]
  by_cases hU : U k r = 0
  · simp only [hU,zero_mul]
    exact near_zero
  by_cases hL : L r i = 0
  · simp only [hL,mul_zero,zero_mul]
    exact near_zero
  refine near_coeff hd _ _ (fun a => fits_linear e l k i r a (hu k r hU) (hl r i hL) ?_)
  exact fun hki => lt_of_le_of_ne (hl r i hL) (fun hh => h ⟨hki,hi hh⟩)
end
end Erdos366.Edge
