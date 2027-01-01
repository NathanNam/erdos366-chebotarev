import ProgEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

def envelope (v : ℝ) := (3*Real.log v + 3)/v^2
def errorRate (v : ℝ) := (4*Real.log v + 6)/v

theorem decay (c k : ℝ) :
    Tendsto (fun v : ℝ => (c*Real.log v + k)/v) atTop (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => Real.log v / v) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have he := (h.const_mul c).add (tendsto_const_nhds (x:=k) |>.div_atTop
    (tendsto_id : Tendsto (fun v : ℝ => v) atTop atTop))
  simpa only [id_eq,mul_zero,add_zero,div_eq_mul_inv,add_mul,mul_assoc] using he

theorem envelope_deriv (v : ℝ) (hv : 1 ≤ v) :
    HasDerivAt (fun w : ℝ => -((3*Real.log w + 6)/w)) (envelope v) v := by
  have hn := (zero_lt_one.trans_le hv).ne'
  have h := ((((Real.hasDerivAt_log hn).const_mul 3).add_const 6).div
    (hasDerivAt_id' v) hn).neg
  convert h using 1
  unfold envelope
  field_simp
  ring

theorem envelope_pos (v : ℝ) (hv : 1 ≤ v) : 0 ≤ envelope v :=
  div_nonneg (by linarith [Real.log_nonneg hv]) (sq_nonneg _)

theorem envelope_tail {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn envelope (Set.Ioi a) ∧
    (∫ v in Set.Ioi a, envelope v) = (3*Real.log a + 6)/a := by
  have hd := fun v (hv : v ∈ Set.Ici a) => envelope_deriv v (ha.trans hv)
  have hp := fun v (hv : v ∈ Set.Ioi a) => envelope_pos v (ha.trans (le_of_lt hv))
  have ht := (decay 3 6).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht,by
    simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms envelope
#print axioms errorRate
#print axioms decay
#print axioms envelope_deriv
#print axioms envelope_pos
#print axioms envelope_tail
