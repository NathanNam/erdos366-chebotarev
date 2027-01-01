import ProgEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

/-- The full pulse and its cut have identical averages below the cutoff. -/
theorem pulse_inside (d : Pulse M) {R v : ℝ} (hv : v < R) :
    avg M (tableSample (pulseTable d R) v) = avg M (tableSample (fullPulse d) v) := by
  exact congrArg (avg M) (funext (fun a => by simp only [tableSample,full_agrees d hv]))

theorem pulse_B_full [NeZero M] (hl : 2 < M) (d : Pulse M) {R : ℝ} (hR : 192 ≤ R) :
    IntegrableOn (fun v => avg M (tableSample (fullPulse d) v) / v) (Set.Ico (1:ℝ) R) ∧
    (∫ v in Set.Ico (1:ℝ) R, avg M (tableSample (fullPulse d) v) / v) =
      tableB M (pulseTable d R) := by
  obtain ⟨D,h0,h1,hd,_⟩ := two_pulse_mesh hl d d hR
  have hi := tableB_avg_integrable h0 hd
  have he := tableB_avg h0 hd
  rw [h1] at hi he
  constructor
  · exact hi.congr_fun (fun _ hv => congrArg (· / _) (pulse_inside d hv.2)) measurableSet_Ico
  · rw [he]
    exact setIntegral_congr_fun measurableSet_Ico
      (fun v hv => congrArg (· / v) (pulse_inside d hv.2).symm)

theorem pulse_R_full [NeZero M] (hl : 2 < M) (d : Pulse M) {R : ℝ} (hR : 192 ≤ R) :
    IntegrableOn (fun v => avg M (tableSample (fullPulse d) v) / v^2) (Set.Ico (1:ℝ) R) ∧
    (∫ v in Set.Ico (1:ℝ) R, avg M (tableSample (fullPulse d) v) / v^2) =
      tableR M (pulseTable d R) := by
  obtain ⟨D,_,h1,hd,_⟩ := two_pulse_mesh hl d d hR
  have hi := avg_integrable hd
  rw [h1] at hi
  constructor
  · exact hi.congr_fun (fun v hv => congrArg (· / v^2) (pulse_inside d hv.2)) measurableSet_Ico
  · have h1R : 1 ≤ R := by linarith
    have hj (a : ℕ) (_ : a ∈ Ico 1 M) : IntegrableOn
        (fun v => (fullPulse d a v:ℝ)/v^2) (Set.Ioc 1 R) :=
      (full_integrable d a).mono_set Set.Ioc_subset_Ioi_self
    simp only [tableR,avg,mass_cut d _ R h1R,intervalIntegral.integral_of_le h1R]
    rw [integral_Ico_eq_integral_Ioc,← integral_finsetSum _ hj,← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v _
    simp only [tableSample,← sum_div,div_right_comm _ (v^2)]

theorem pulse_mean_mem (hm : M.Prime) (d : Pulse M) (v : ℝ) :
    avg M (tableSample (fullPulse d) v) ∈ Set.Icc (0:ℝ) 1 := by
  have hm' : 1 < (M:ℝ) := by exact_mod_cast hm.one_lt
  have hp := (sub_pos.mpr hm').le
  constructor
  · exact div_nonneg (sum_nonneg fun a _ => Nat.cast_nonneg _) hp
  · refine le_trans ?_ (avg_flat hm 1).le
    apply div_le_div_of_nonneg_right _ hp
    refine sum_le_sum (fun a _ => ?_)
    have h : fullPulse d a v ≤ 1 := truncated_binary _ _ _ _ _ _ _
    unfold tableSample
    exact_mod_cast h

theorem pulse_B_bound [NeZero M] (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    {R : ℝ} (hR : 192 ≤ R) : |tableB M (pulseTable d R)| ≤ Real.log R := by
  have h1R : 1 ≤ R := by linarith
  have hp := zero_lt_one.trans_le h1R
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h1R]
    exact continuousOn_id.inv₀ (fun _ ht => (zero_lt_one.trans_le ht.1).ne')
  rw [← (pulse_B_full hl d hR).2,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ v in Set.Ico (1:ℝ) R, v⁻¹ := by
      apply norm_integral_le_of_norm_le ((intervalIntegrable_iff_integrableOn_Ico_of_le h1R).mp hi)
      filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
      have h := pulse_mean_mem hm d v
      have hv' := zero_lt_one.trans_le hv.1
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg h.1 hv'.le),← one_div]
      exact div_le_div_of_nonneg_right h.2 hv'.le
    _ = _ := by
      rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le h1R,
        integral_inv_of_pos zero_lt_one hp,div_one]

theorem pulse_R_integral [NeZero M] (hl : 2 < M) (d : Pulse M) :
    IntegrableOn (fun v => avg M (tableSample (fullPulse d) v) / v^2) (Set.Ioi (1:ℝ)) ∧
    (∫ v in Set.Ioi (1:ℝ), avg M (tableSample (fullPulse d) v) / v^2) = pulseR d := by
  have hi : IntegrableOn (fun v => avg M (tableSample (fullPulse d) v) / v^2)
      (Set.Ioi (1:ℝ)) := by
    have hj (a : ℕ) (_ : a ∈ Ico 1 M) := full_integrable d a
    refine ((integrable_finsetSum _ hj).div_const ((M:ℝ)-1)).congr ?_
    filter_upwards with v
    simp only [avg,tableSample,← sum_div,div_right_comm _ (v^2)]
  refine ⟨hi,?_⟩
  have ht := intervalIntegral_tendsto_integral_Ioi 1 hi
    (tendsto_id : Tendsto (fun R : ℝ => R) atTop atTop)
  apply tendsto_nhds_unique _ (tendsto_nhds_limUnder (mass_converges d))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (192:ℝ)] with R hR
  rw [id_eq,intervalIntegral.integral_of_le (by linarith : 1 ≤ R),← integral_Ico_eq_integral_Ioc]
  exact (pulse_R_full hl d hR).2

theorem pulse_mass_rate [NeZero M] (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    {R : ℝ} (hR : 192 ≤ R) : |tableR M (pulseTable d R) - pulseR d| ≤ 1/R := by
  have h1R : 1 ≤ R := by linarith
  have hp := zero_lt_one.trans_le h1R
  obtain ⟨hi,he⟩ := pulse_R_integral hl d
  have hs : Set.Ioi R ⊆ Set.Ioi (1:ℝ) := Set.Ioi_subset_Ioi h1R
  rw [← (pulse_R_full hl d hR).2,integral_Ico_eq_integral_Ioc,← he,← Set.Ioi_sdiff_Ioi,
    setIntegral_sdiff measurableSet_Ioi hi hs,sub_right_comm,sub_self,zero_sub,abs_neg,
    ← Real.norm_eq_abs]
  have hr : (-2:ℝ) < -1 := by norm_num
  calc
    _ ≤ ∫ v in Set.Ioi R, v ^ (-2:ℝ) := by
      apply norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt hr hp)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have h := pulse_mean_mem hm d v
      have hv' := hp.trans (Set.mem_Ioi.mp hv)
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg h.1 (sq_nonneg v)),Real.rpow_neg hv'.le,
        Real.rpow_two,← one_div]
      exact div_le_div_of_nonneg_right h.2 (sq_nonneg v)
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt hr hp,show (-2:ℝ)+1 = -1 by norm_num,
        Real.rpow_neg hp.le,Real.rpow_one]
      ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms pulse_inside
#print axioms pulse_B_full
#print axioms pulse_R_full
#print axioms pulse_mean_mem
#print axioms pulse_B_bound
#print axioms pulse_R_integral
#print axioms pulse_mass_rate
