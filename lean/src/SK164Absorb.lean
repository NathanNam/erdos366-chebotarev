import SK164Power
import SK164Li
namespace Erdos366.Skeleton.Neutral
open MeasureTheory Filter Finset Real
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Linear growth suffices, even when the convention for Li adds an
unknown field-dependent constant. -/
theorem old_li_linear (L : ℝ → ℝ) {D : ℝ}
    (hs : ∀ᶠ t : ℝ in atTop, L t = (∫ u in (2:ℝ)..t, 1 / log u) + D) :
    ∀ᶠ t : ℝ in atTop, |L t| ≤ (1 / log 2 + |D|) * t := by
  filter_upwards [hs,eventually_ge_atTop 2] with t ht h2
  rw [ht,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (old_li_bound h2)
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_two.trans h2)))

/-- No exceptional zero has to be ruled out or separated by a uniform
gap. The threshold may depend on β. The rate c is retained. -/
theorem old_absorb (N L : ℝ → ℝ) (d β c A C : ℝ)
    (hL : ∀ᶠ t : ℝ in atTop, HasDerivAt L (1 / log t) t)
    (hβ : 0 < β) (hb : β < 1) (hA : 0 ≤ A) (hC : 0 < C)
    (h : ∀ᶠ t : ℝ in atTop, |N t - d * L t| ≤
      A * |L (t ^ β)| + C * t * exp (-(c * √(log t)))) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℝ in atTop,
      |N t - d * (∫ u in (2:ℝ)..t, 1 / log u)| ≤ B * t * exp (-(c * √(log t))) := by
  obtain ⟨D,hs⟩ := old_li_shift L hL
  let M := 1 / log 2 + |D|
  have hM : 0 < M := add_pos_of_pos_of_nonneg
    (one_div_pos.mpr (Real.log_pos one_lt_two)) (abs_nonneg _)
  refine ⟨A * M + C + |d * D|, by positivity, ?_⟩
  have hu := tendsto_rpow_atTop hβ
  filter_upwards [hs,h,old_power_tail hb c,hu.eventually (eventually_ge_atTop 1),
    hu.eventually (old_li_linear L hs)] with t ht he hp h1 hl
  have hli : |L (t ^ β)| ≤ M * (t * exp (-(c * √(log t)))) :=
    hl.trans (mul_le_mul_of_nonneg_left hp hM.le)
  calc
    _ = |(N t - d * L t) + d * D| := by rw [ht]; congr 1; ring
    _ ≤ |N t - d * L t| + |d * D| := abs_add_le _ _
    _ ≤ (A * (M * (t * exp (-(c * √(log t))))) + C * t * exp (-(c * √(log t)))) +
        |d * D| * (t * exp (-(c * √(log t)))) :=
      add_le_add (he.trans (add_le_add (mul_le_mul_of_nonneg_left hli hA) le_rfl))
        (le_mul_of_one_le_right (abs_nonneg _) (h1.trans hp))
    _ = _ := by ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_li_linear
#print axioms Erdos366.Skeleton.Neutral.old_absorb
