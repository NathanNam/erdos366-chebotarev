import TailRegularGrowth

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M : ℕ}

theorem count_measurable (d : Pulse M) (f : (ℕ × ℕ) × ℕ → ℝ) :
    Measurable (fun v => f ((botN d v, topN d v), baseN d v)) := by
  have ht : Measurable (topN d) := (measurable_id.div_const _).nat_floor
  have ha : Measurable (botN d) := (measurable_id.div_const _).nat_floor
  have hc : Measurable (baseN d) := (measurable_const.mul measurable_id).nat_floor
  exact (measurable_of_countable (f := f)).comp ((ha.prodMk ht).prodMk hc)

theorem pulse_regular (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun v => coeff χ (tableSample (fullPulse d) v)) (-s) ∧
    DifferentiableAt ℂ (mellin (fun v => coeff χ (tableSample (fullPulse d) v))) (-s) := by
  let X := fun v : ℝ => fun b : ℕ => tally M (residue d b) (botN d v) (topN d v) - (baseN d v:ℝ)
  have e : (fun v => coeff χ (tableSample (fullPulse d) v)) = clipped (fun v => coeff χ (X v)) := by
    funext v
    by_cases hv : 1 ≤ v
    · simp only [clipped,hv,↓reduceIte,coeff]
      congr 1
      apply sum_congr rfl
      intro b hb
      simp only [tableSample,pulse_count hm hl d hb (zero_lt_one.trans_le hv),X]
    · simp [clipped,hv,coeff,tableSample,fullPulse,pulseTable,truncatedAt,Set.mem_Ico]
  rw [e]
  refine coeff_regular χ X ?_ ?_ hs
  · intro b _
    exact count_measurable d (fun p => tally M (residue d b) p.1.1 p.1.2 - (p.2:ℝ))
  intro v hv b hb
  have hv' := zero_lt_one.trans_le hv
  change |tally M (residue d b) (botN d v) (topN d v) - (baseN d v:ℝ)| ≤ _
  rw [← pulse_count hm hl d hb hv',abs_of_nonneg (Nat.cast_nonneg _)]
  have h : (fullPulse d b v:ℝ) ≤ 1 := by exact_mod_cast (small_pulse d b).1 v hv'
  linarith [Real.log_nonneg hv]

theorem err_regular (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (clipped (fun v => coeff χ (fun b => remainder d b v))) (-s) ∧
    DifferentiableAt ℂ (mellin (clipped (fun v => coeff χ (fun b => remainder d b v)))) (-s) := by
  refine coeff_regular χ (fun v b => remainder d b v) ?_ ?_ hs
  · intro b _
    have hh : Measurable (H d b) := count_measurable d (fun p =>
      logSegment M (residue d b) p.1.1 p.1.2 - Real.log (Nat.factorial p.2) +
        Real.log M / ((M:ℝ)-1) * (((p.1.2/M:ℕ):ℝ) - ((p.1.1/M:ℕ):ℝ)))
    exact hh.sub (measurable_const.mul measurable_id)
  · intro v hv b hb
    exact response_error hm hl d hb hv

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms count_measurable
#print axioms pulse_regular
#print axioms err_regular
