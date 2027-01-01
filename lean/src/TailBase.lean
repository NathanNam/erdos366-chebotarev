import ProgEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

def hiRate (d : Pulse M) := 1 / d.l
def loRate (d : Pulse M) := 1 / d.r
def widthRate (d : Pulse M) := largeSlope d - smallSlope d
def xlog (t : ℝ) := t * Real.log t

def leading (d : Pulse M) :=
  (xlog (hiRate d) - xlog (loRate d)) / M - xlog (widthRate d) +
    widthRate d * Real.log M / ((M:ℝ)-1)

theorem rate_bounds (hl : 2 < M) (d : Pulse M) :
    0 < loRate d ∧ loRate d < hiRate d ∧ hiRate d ≤ 1 ∧
    0 < widthRate d ∧ widthRate d ≤ 1 := by
  have hL := zero_lt_one.trans_le d.lower
  have hR := hL.trans d.width
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hA : hiRate d ≤ 1 := div_le_self zero_le_one d.lower
  refine ⟨one_div_pos.mpr hR,one_div_lt_one_div_of_lt hL d.width,hA,
    (pulse_slopes hl d).2,?_⟩
  have he : largeSlope d = hiRate d/M := by unfold largeSlope hiRate; ring
  exact (sub_le_self _ (pulse_slopes hl d).1.le).trans
    (he.le.trans ((div_le_self (one_div_pos.mpr hL).le hm).trans hA))

theorem width_eq (d : Pulse M) :
    widthRate d = (hiRate d - loRate d)/M := by
  unfold widthRate largeSlope smallSlope hiRate loRate
  ring

theorem top_eq (d : Pulse M) (v : ℝ) : topN d v = ⌊hiRate d * v⌋₊ := by
  unfold topN hiRate
  congr 1
  ring

theorem bot_eq (d : Pulse M) (v : ℝ) : botN d v = ⌊loRate d * v⌋₊ := by
  unfold botN loRate
  congr 1
  ring

theorem top_div (d : Pulse M) (v : ℝ) : topN d v / M = ⌊(hiRate d/M) * v⌋₊ := by
  rw [div_mul_eq_mul_div,Nat.floor_div_natCast,top_eq]

theorem bot_div (d : Pulse M) (v : ℝ) : botN d v / M = ⌊(loRate d/M) * v⌋₊ := by
  rw [div_mul_eq_mul_div,Nat.floor_div_natCast,bot_eq]

theorem log_diff {j B A : ℕ} (h : B ≤ A) :
    logSegment M j B A = logSegment M j 0 A - logSegment M j 0 B := by
  have hd : Disjoint (segment M j 0 B) (segment M j B A) := by
    apply disjoint_left.mpr
    intro k hk hk'
    exact (mem_Ioc.mp (mem_filter.mp hk').1).1.not_ge (mem_Ioc.mp (mem_filter.mp hk).1).2
  have hu : segment M j 0 A = segment M j 0 B ∪ segment M j B A := by
    unfold segment
    rw [← filter_union,Ioc_union_Ioc_eq_Ioc (Nat.zero_le B) h]
  rw [logSegment,logSegment,logSegment,hu,sum_union hd,add_sub_cancel_left]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms hiRate
#print axioms loRate
#print axioms widthRate
#print axioms xlog
#print axioms leading
#print axioms rate_bounds
#print axioms width_eq
#print axioms top_eq
#print axioms bot_eq
#print axioms top_div
#print axioms bot_div
#print axioms log_diff
