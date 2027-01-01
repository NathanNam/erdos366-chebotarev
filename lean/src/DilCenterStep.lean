import DilChar
import DilPulse
import DilGrid
import DilCutBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M : ℕ}

theorem dilated_grid_int (χ : DirichletCharacter ℂ M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => gridCoeff χ s (v/x)) (Set.Ioi 0) := by
  have hm : MellinConvergent (gridCoeff χ s) 1 := by
    unfold gridCoeff
    simpa only [neg_neg] using (table_mellin χ hg (by norm_num : (-1:ℂ) ≠ 0)).1
  have hi := (MellinConvergent.comp_mul_left (inv_pos.mpr hx)).mpr hm
  simpa only [MellinConvergent,sub_self,Complex.cpow_zero,one_smul,div_eq_inv_mul] using hi

theorem step_int (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s))
    (n : ℕ) (R : ℝ) : IntegrableOn (stepTerm χ d s n) (Set.Ico 1 R) := by
  by_cases hn : n = 0
  · subst n
    unfold stepTerm
    simp [twist]
  obtain ⟨C,hp⟩ := pulse_good hm hl χ d
  have hcut : Set.Ico (1:ℝ) R ⊆ Set.Ioi (1/2:ℝ) :=
    fun _ hv => lt_of_lt_of_le (by norm_num) hv.1
  have hp' := (cell_tail_int hp (fun _ hv => pulse_small hm χ d hv)
    (by norm_num : (0:ℝ)<1/2)).mono_set hcut
  have hg' := (dilated_grid_int χ s hg (show (0:ℝ) < n by positivity)).mono_set
    (show Set.Ico (1:ℝ) R ⊆ Set.Ioi 0 from fun _ hv => zero_lt_one.trans_le hv.1)
  apply Integrable.const_mul
  apply hg'.integrable.mul_bdd (c := 1) hp'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
  have hv' := zero_lt_one.trans_le hv.1
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hv'.le]
  exact div_le_one_of_le₀ ((pulse_small hm χ d hv').trans (one_le_pow₀ hv.1)) (sq_nonneg _)

theorem step_integral (χ : DirichletCharacter ℂ M) (d : Pulse M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) (n : ℕ) (R : ℝ) :
    (∫ v in Set.Ico (1:ℝ) R, stepTerm χ d s n v) =
    twist χ n * dilation (clippedShift (pulseShift χ d) R) (gridCoeff χ s) (n:ℝ) := by
  let f := fun v : ℝ => twist χ n *
      (gridCoeff χ s (v/n) * (clippedShift (pulseShift χ d) R v / (v:ℂ)^2))
  have h : Set.EqOn (stepTerm χ d s n) f (Set.Ico (1:ℝ) R) := by
    intro v hv
    simp only [stepTerm,f,clippedShift,ite_eq_left hv.2]
  rw [setIntegral_congr_fun measurableSet_Ico h,dilation,← integral_const_mul]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun _ hv => zero_lt_one.trans_le hv.1)
  intro v hv
  by_cases hR : v < R
  · have hv' : v < 1 := lt_of_not_ge (fun hv' => hv.2 ⟨hv',hR⟩)
    by_cases hn : n = 0
    · simp [twist,hn]
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    simpa only [stepTerm,clippedShift,ite_eq_left hR] using
      step_zero χ d s hg hv.1 (hv'.trans_le h1)
  · simp [clippedShift,hR]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms dilated_grid_int
#print axioms step_int
#print axioms step_integral
