import C64Orbit

namespace Erdos366.Rho
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open Set Filter MeasureTheory
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Profile Erdos366.Columns

/-- Each half-open geometric interval meets each positive q-orbit once at most. -/
theorem simple_of_range {q a : ℝ} (hq : 1 < q) (ha : 0 < a) {b : Set ℝ}
    (hb : b ⊆ Ico a (q*a)) : SimpleBand q b := by
  filter_upwards [logHaar_ae_pos] with r hr
  have aux {i : ℤ} (hi : q^i*r ∈ b) : q^i*(r/a) ∈ Ico 1 q := by
    rw [← mul_div_assoc]
    exact ⟨(one_le_div ha).mpr (hb hi).1,(div_lt_iff₀ ha).mpr (hb hi).2⟩
  exact fun _ _ hi hj => unique_interval hq (div_pos hr ha) (aux hi) (aux hj)

/-- Reassemble a window from two restrictions. The possibly arbitrary
values at nonpositive arguments do not matter to logarithmic Haar measure. -/
theorem split_rejoin {X : ℝ} (hX : 0 ≤ X) {b s t : Set ℝ} (hst : b ⊆ s ∪ t)
    {f : ℝ → ℝ} (he : ∀ r, 0 < r → f r ≤ level b X r) :
    ((f ⊓ level s X) ⊔ (f ⊓ level t X)) =ᵐ[logHaar] f := by
  filter_upwards [logHaar_ae_pos] with r hr
  rw [Pi.sup_apply,Pi.inf_apply,Pi.inf_apply]
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  have h := he r hr
  by_cases hb : r ∈ b
  · rw [level,indicator_of_mem hb] at h
    rcases hst hb with hs|ht
    · rw [level,indicator_of_mem hs]
      exact le_sup_of_le_left (le_inf le_rfl h)
    · simp only [level,indicator_of_mem ht]
      exact le_sup_of_le_right (le_inf le_rfl h)
  · rw [level,indicator_of_notMem hb] at h
    apply le_sup_of_le_left
    refine le_inf le_rfl (h.trans ?_)
    by_cases hs : r ∈ s
    · rw [level,indicator_of_mem hs]
      exact div_nonneg hX hr.le
    · rw [level,indicator_of_notMem hs]

end
end Erdos366.Rho
