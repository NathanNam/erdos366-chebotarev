import DilCutBase
import DilGrid
import DilPulse

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {M : ℕ}

/-- The constant comes only from the two endpoints of each scaled grid
cell and the primitive bound. It is independent of the cutoff R. -/
theorem grid_cut_bound (hm : M.Prime) (hl : 2 < M)
    (χ : DirichletCharacter ℂ M) (d : Pulse M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ x : ℝ, 0 < x →
      ‖dilation (clippedShift (pulseShift χ d) R) (gridCoeff χ s) x‖ ≤ C / x^2 := by
  obtain ⟨K,hp⟩ := pulse_good hm hl χ d
  refine ⟨∑ i ∈ range grid.N, ‖gridCoeff χ s (grid.z i)‖ *
    (2*K / (grid.z i)^2 + 2*K / (grid.z (i+1))^2),?_⟩
  intro R hR x hx
  have hc := good_clipped hp (zero_le_one.trans hR)
  have hb := clipped_small (p := pulseShift χ d) (fun _ hv => pulse_small hm χ d hv) R
  have hi (u : ℝ) (hu : 0 < u) := cell_tail_int hc hb hu
  rw [grid_expansion χ s hg hi hx,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,mul_div_assoc,add_div]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le ..).trans
  rw [← div_mul_eq_div_div,← div_mul_eq_div_div,← mul_pow,← mul_pow]
  exact add_le_add (cell_tail_bound hc hb (mul_pos (grid_pos i) hx))
    (cell_tail_bound hc hb (mul_pos (grid_pos (i+1)) hx))

/-- The table vanishes at its upper endpoint, so equality also holds
when the cutoff is exactly 192 times the dilation. -/
theorem grid_cut_eq (χ : DirichletCharacter ℂ M) (d : Pulse M)
    (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s))
    {R x : ℝ} (hx : 0 < x) (hr : 192*x ≤ R) :
    dilation (clippedShift (pulseShift χ d) R) (gridCoeff χ s) x = gridJ χ d s x := by
  unfold gridJ dilation
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only
  by_cases hvR : v < R
  · rw [clippedShift,ite_eq_left hvR]
  have htop : 192 ≤ v/x := (le_div_iff₀ hx).mpr (hr.trans (le_of_not_gt hvR))
  have hn : v/x ∉ Set.Ico (grid.z 0) (grid.z grid.N) := by
    rw [show grid.z grid.N = 192 by norm_num [grid]]
    exact fun h => htop.not_gt h.2
  have hz (b : ℕ) (hb : b ∈ Ico 1 M) :
      χ (b : ZMod M) * (tableSample (tableBit s) (v/x) b:ℂ) = 0 := by
    have he : tableBit s b (v/x) = 0 := (hg b hb).off_grid () _ (div_pos hv hx) hn
    simp [tableSample,he]
  have he : gridCoeff χ s (v/x) = 0 := by
    rw [gridCoeff,coeff,sum_eq_zero hz,zero_div]
  rw [he,zero_mul,zero_mul]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms grid_cut_bound
#print axioms grid_cut_eq
