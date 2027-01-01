import AbelMeanDef

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem fluct_low (f : ℝ → ℂ) (K : ℂ) {x : ℝ} (hx : x ≤ 1) :
    IntervalIntegrable (fluct f K) volume 0 x ∧ prim (fluct f K) x = 0 := by
  have he : Set.EqOn (fluct f K) (fun _ => 0) (Set.uIoo 0 x) := by
    intro v hv
    have hlt : v < 1 := lt_of_lt_of_le hv.2 (max_le zero_le_one hx)
    simp [fluct, clipped, hlt.not_ge]
  constructor
  · exact (intervalIntegrable_congr_uIoo he).mpr intervalIntegrable_const
  · rw [prim, intervalIntegral.integral_congr_uIoo he]
    simp

theorem MeansTo.high {f : ℝ → ℂ} {K : ℂ} (h : MeansTo f K) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fluct f K) volume 0 x ∧
    prim (fluct f K) x = conj (∫ t in (1:ℝ)..x, f t - K) := by
  have he : Set.EqOn (fluct f K) (fun t => conj (f t - K)) (Set.Ioc 1 x) := by
    intro t ht
    simp [fluct, clipped, ht.1.le]
  have hi : IntervalIntegrable (fluct f K) volume 1 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx,
      integrableOn_congr_fun he measurableSet_Ioc]
    exact Complex.conjLIE.integrable_comp_iff.mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (h.int x hx))
  obtain ⟨hl, hp⟩ := fluct_low f K (le_refl 1)
  refine ⟨hl.trans hi, ?_⟩
  rw [prim, ← intervalIntegral.integral_add_adjacent_intervals hl hi, ← prim, hp, zero_add,
    intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx,
    setIntegral_congr_fun measurableSet_Ioc he, integral_conj]

theorem MeansTo.local_int {f : ℝ → ℂ} {K : ℂ} (h : MeansTo f K) (x : ℝ) :
    IntervalIntegrable (fluct f K) volume 0 x := by
  rcases le_total x 1 with hx|hx
  · exact (fluct_low f K hx).1
  · exact (h.high hx).1

theorem MeansTo.regular {f : ℝ → ℂ} {K : ℂ} (h : MeansTo f K) {z : ℂ} (hz : z.re < 2) :
    MellinConvergent (prim (fluct f K)) (z-2) ∧
    DifferentiableAt ℂ (mellin (prim (fluct f K))) (z-2) := by
  have ht : Continuous (prim (fluct f K)) :=
    intervalIntegral.continuous_primitive
      (fun a b => (h.local_int a).symm.trans (h.local_int b)) 0
  obtain ⟨C, hc, hb⟩ := h.bound
  have hs : 0 < ((2:ℂ)-z).re := by simp [Complex.sub_re, hz]
  rw [← neg_sub (2:ℂ) z]
  refine logarithmic_regular ht.measurable (fun x hx => (fluct_low f K hx.le).2) hc ?_ hs
  intro x hx
  rw [(h.high hx).2, Complex.norm_conj]
  exact (hb x hx).trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_nonneg hx]) hc)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms fluct_low
#print axioms MeansTo.high
#print axioms MeansTo.local_int
#print axioms MeansTo.regular
