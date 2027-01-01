import DilBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr Asymptotics
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {M : ℕ}

theorem grid_coeff_off (χ : DirichletCharacter ℂ M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) {v : ℝ} (hv : 0 < v)
    (ho : v ∉ Set.Ico (1:ℝ) 192) : gridCoeff χ s v = 0 := by
  have hn : v ∉ Set.Ico (grid.z 0) (grid.z grid.N) := by
    rwa [show grid.z 0 = 1 by norm_num [grid],show grid.z grid.N = 192 by norm_num [grid]]
  have hz (b : ℕ) (hb : b ∈ Ico 1 M) :
      χ (b : ZMod M) * (tableSample (tableBit s) v b:ℂ) = 0 := by
    have he : tableBit s b v = 0 := (hg b hb).off_grid () v hv hn
    simp [tableSample,he]
  rw [gridCoeff,coeff,sum_eq_zero hz,zero_div]

/-- The finite test has a differentiable Mellin transform at every argument.
The negative argument contributes the minus sign. -/
theorem grid_has_deriv (χ : DirichletCharacter ℂ M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) (z : ℂ) :
    HasDerivAt (fun w : ℂ => mellin (gridCoeff χ s) (-w))
      (-mellin (fun v : ℝ => Real.log v • gridCoeff χ s v) (-z)) z := by
  have hi : IntegrableOn (gridCoeff χ s) (Set.Ioi 0) := by
    have h := (table_mellin χ hg (by norm_num : (-1:ℂ) ≠ 0)).1
    unfold gridCoeff
    simpa only [MellinConvergent,neg_neg,sub_self,Complex.cpow_zero,one_smul] using h
  have htop : gridCoeff χ s =O[atTop] (fun v : ℝ => v ^ (-((-z).re+1))) := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop (192:ℝ)] with v hv
    rw [grid_coeff_off χ s hg (by linarith : 0 < v) (fun hm => hv.not_gt hm.2),norm_zero]
    exact norm_nonneg _
  have hbot : gridCoeff χ s =O[𝓝[>] 0] (fun v : ℝ => v ^ (-((-z).re-1))) := by
    apply IsBigO.of_bound'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with v hv hv1
    have h1 : v < 1 := hv1
    rw [grid_coeff_off χ s hg hv (fun hm => h1.not_ge hm.1),norm_zero]
    exact norm_nonneg _
  have h := (mellin_hasDerivAt_of_isBigO_rpow (s := -z) hi.locallyIntegrableOn
    htop (by linarith) hbot (by linarith)).2
  simpa only [Function.comp_def,mul_neg,mul_one] using h.comp z (hasDerivAt_id' z).neg

theorem grid_analytic (χ : DirichletCharacter ℂ M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) (z : ℂ) :
    _root_.AnalyticAt ℂ (fun w : ℂ => mellin (gridCoeff χ s) (-w)) z := by
  have h : DifferentiableOn ℂ (fun w : ℂ => mellin (gridCoeff χ s) (-w)) Set.univ :=
    fun w _ => (grid_has_deriv χ s hg w).differentiableAt.differentiableWithinAt
  exact h.analyticOnNhd isOpen_univ z (Set.mem_univ _)

/-- Principal component at one, with an optional real multiplier on the grid. -/
theorem grid_weighted_one (hm : M.Prime) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) (a : ℝ → ℝ) :
    mellin (fun v => a v • gridCoeff (1 : DirichletCharacter ℂ M) s v) (-1) =
      ((∫ v in Set.Ico (1:ℝ) 192, a v * massWeight M (tableBit s) v) : ℝ) := by
  rw [mellin,← integral_complex_ofReal]
  refine Eq.trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (show Set.Ico (1:ℝ) 192 ⊆ Set.Ioi 0 from fun _ hv => zero_lt_one.trans_le hv.1) ?_)
    (setIntegral_congr_fun measurableSet_Ico ?_)
  · intro v hv
    simp only [grid_coeff_off 1 s hg hv.1 hv.2,smul_zero]
  · intro v _
    dsimp only
    rw [gridCoeff,coeff_principal hm,massWeight,Complex.real_smul,smul_eq_mul,
      show (-1:ℂ)-1 = -((2:ℕ):ℂ) by norm_num,Complex.cpow_neg,Complex.cpow_natCast]
    push_cast
    ring

theorem grid_one (hm : M.Prime) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) :
    mellin (gridCoeff (1 : DirichletCharacter ℂ M) s) (-1) = (tableR M (tableBit s) : ℂ) := by
  simpa only [one_smul,one_mul,massWeight_value hg] using grid_weighted_one hm s hg (fun _ => 1)

theorem grid_deriv_one (hm : M.Prime) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) :
    HasDerivAt (fun z : ℂ => mellin (gridCoeff (1 : DirichletCharacter ℂ M) s) (-z))
      (-(testMoment M (tableBit s) : ℂ)) 1 := by
  have h := grid_has_deriv 1 s hg 1
  rw [grid_weighted_one hm s hg Real.log] at h
  exact h

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms grid_coeff_off
#print axioms grid_has_deriv
#print axioms grid_analytic
#print axioms grid_weighted_one
#print axioms grid_one
#print axioms grid_deriv_one
