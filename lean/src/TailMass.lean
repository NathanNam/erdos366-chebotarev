import TailScale
import TailMoment
import TailAlgebra

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M : ℕ}

theorem pulse_R_floors [NeZero M] (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    {R : ℝ} (hR : 192 ≤ R) :
    tableR M (pulseTable d R) =
    ((floorInt (hiRate d) R - floorInt (loRate d) R) -
      (floorInt (hiRate d / M) R - floorInt (loRate d / M) R)) / ((M:ℝ)-1) -
      floorInt (widthRate d) R := by
  obtain ⟨hb,hab,ha1,hc,hc1⟩ := rate_bounds hl d
  have hm1 : 1 < (M:ℝ) := by exact_mod_cast hm.one_lt
  have hm0 := zero_lt_one.trans hm1
  have hr : 1 ≤ R := by linarith
  have ha := hb.trans hab
  have hb1 := hab.le.trans ha1
  have ia := (floor_int ha ha1 hr).integrable
  have ib := (floor_int hb hb1 hr).integrable
  have iam := (floor_int (div_pos ha hm0) ((div_le_self ha.le hm1.le).trans ha1) hr).integrable
  have ibm := (floor_int (div_pos hb hm0) ((div_le_self hb.le hm1.le).trans hb1) hr).integrable
  have ic := (floor_int hc hc1 hr).integrable
  rw [← (pulse_R_full hl d hR).2]
  calc
    _ = ∫ v in Set.Ico (1:ℝ) R, ((floorDensity (hiRate d) v - floorDensity (loRate d) v) -
        (floorDensity (hiRate d / M) v - floorDensity (loRate d / M) v)) / ((M:ℝ)-1) -
        floorDensity (widthRate d) v := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro v hv
      dsimp only
      rw [unscaled_mean hm hl d (zero_lt_one.trans_le hv.1),top_div,bot_div,top_eq,bot_eq]
      unfold floorDensity baseN widthRate
      ring
    _ = _ := by
      unfold floorInt
      rw [← integral_sub' ia ib, ← integral_sub' iam ibm,
          ← integral_sub' (ia.sub ib) (iam.sub ibm), ← integral_div,
          ← integral_sub (((ia.sub ib).sub (iam.sub ibm)).div_const ((M:ℝ)-1)) ic]
      rfl

theorem leading_eq [NeZero M] (hm : M.Prime) (hl : 2 < M) (d : Pulse M) :
    pulseR d = leading d := by
  obtain ⟨hb,hab,ha1,hc,hc1⟩ := rate_bounds hl d
  have hm1 : 1 < (M:ℝ) := by exact_mod_cast hm.one_lt
  have hm0 := zero_lt_one.trans hm1
  have ha := hb.trans hab
  have hb1 := hab.le.trans ha1
  have h₁ := (floor_limit ha ha1).sub (floor_limit hb hb1)
  have h₂ := (floor_limit (div_pos ha hm0) ((div_le_self ha.le hm1.le).trans ha1)).sub
    (floor_limit (div_pos hb hm0) ((div_le_self hb.le hm1.le).trans hb1))
  have h := ((h₁.sub h₂).div_const ((M:ℝ)-1)).sub (floor_limit hc hc1)
  unfold pulseR
  apply Tendsto.limUnder_eq
  rw [← mean_cancel hl d]
  apply h.congr'
  filter_upwards [eventually_ge_atTop (192:ℝ)] with R hR
  rw [pulse_R_floors hm hl d hR]
  exact mean_basis hl d _ _ _ _ _ (floorInt 1 R)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms pulse_R_floors
#print axioms leading_eq
