import ProgCountSpan

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M b : ℕ}

theorem count_index (hm : M.Prime) (d : Pulse M) (hb : b ∈ Ico 1 M) :
    0 < residue d b ∧ residue d b < M := by
  refine ⟨Nat.pos_of_ne_zero ?_,Nat.mod_lt _ hm.pos⟩
  intro h
  rcases hm.dvd_mul.mp (Nat.dvd_of_mod_eq_zero (show d.a*b % M = 0 from h)) with h|h
  · exact Nat.not_dvd_of_pos_of_lt d.positive d.below h
  · exact Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hb).1 (mem_Ico.mp hb).2 h

theorem count_floor_bounds (hl : 2 < M) (d : Pulse M) {v : ℝ} (hv : 0 < v) :
    botN d v ≤ topN d v ∧ baseN d v ≤ topN d v ∧ topN d v ≤ ⌊v⌋₊ := by
  have hL := zero_lt_one.trans_le d.lower
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hs := (pulse_slopes hl d).1
  refine ⟨Nat.floor_mono (div_le_div_of_nonneg_left hv.le hL d.width.le),
    Nat.floor_mono ?_,Nat.floor_mono (div_le_self hv.le d.lower)⟩
  calc
    _ ≤ largeSlope d * v := mul_le_mul_of_nonneg_right (sub_le_self _ hs.le) hv.le
    _ = v / d.l / M := by unfold largeSlope; ring
    _ ≤ v / d.l := div_le_self (by positivity) hm

/-- The left endpoint on the integer side is excluded and the right endpoint is included. -/
theorem pulse_count (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (hb : b ∈ Ico 1 M) {v : ℝ} (hv : 0 < v) :
    (fullPulse d b v:ℝ) = tally M (residue d b) (botN d v) (topN d v) - (baseN d v : ℝ) := by
  obtain ⟨hj,hjM⟩ := count_index hm d hb
  obtain ⟨hBA,hhA,hA⟩ := count_floor_bounds hl d hv
  rcases le_or_gt 1 v with ht|ht
  · have hL := zero_lt_one.trans_le d.lower
    have hR := hL.trans d.width
    have hd := (pulse_slopes hl d).2
    rw [pulse_jumps d b ht,tally_difference hBA,topN,botN,baseN,
      prefix_tally hj hjM (div_nonneg hv.le hL.le),
      prefix_tally hj hjM (div_nonneg hv.le hR.le),
      natCast_floor_eq_intCast_floor (mul_pos hd hv).le]
    have e₁ : largeSlope d * v = v/d.l/M := by unfold largeSlope; ring
    have e₂ : smallSlope d * v = v/d.r/M := by unfold smallSlope; ring
    simp only [jumpCount,e₁,e₂,shiftPhase,residue,add_zero]
  · have hz : ⌊v⌋₊ = 0 := Nat.floor_eq_zero.mpr ht
    have ha : topN d v = 0 := by omega
    have he : botN d v = 0 := by omega
    have hh : baseN d v = 0 := by omega
    rw [(small_pulse d b).2 v hv ht,tally_difference hBA,ha,he,hh]
    simp

theorem pulse_scaled (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (hb : b ∈ Ico 1 M) {v : ℝ} (hv : 0 < v) {q : ℕ} (hq : 0 < q) :
    (fullPulse d b (v/q):ℝ) =
      tally M (residue d b) (botN d v / q) (topN d v / q) - ((baseN d v / q : ℕ):ℝ) := by
  rw [pulse_count hm hl d hb (div_pos hv (by exact_mod_cast hq))]
  simp only [botN,topN,baseN,div_right_comm v (q:ℝ) d.l,
    div_right_comm v (q:ℝ) d.r,← mul_div_assoc,Nat.floor_div_natCast]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms count_index
#print axioms count_floor_bounds
#print axioms pulse_count
#print axioms pulse_scaled
