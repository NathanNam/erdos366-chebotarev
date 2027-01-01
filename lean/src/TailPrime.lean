import TailReverse
import TailTest
import PntBridge

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Weighted93 Global366.PulsePNT

theorem fixed_converges {M : ℕ} [NeZero M] (hm : M.Prime) (hl : 2 < M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) :
    Tendsto (testPrime d s) atTop (𝓝 (arithmeticValue d s)) :=
  actual_limit hm hl (scalar_iff_pnt.mpr pnt) d s hg

theorem fixed_negative {M : ℕ} [NeZero M] (hm : M.Prime) (hl : 2 < M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) :
    fixedTarget d s = -totalArch M (fullPulse d) (tableBit s) := by
  have h := spectral_identity hm (ready_pulse d) (ready_test s hg)
    (controlled_pulse hl d) (controlled_test s hg) (common_fixed hl d s hg)
  unfold SpectralIdentity at h
  rw [h]
  exact eq_neg_of_add_eq_zero_right (on_components (M:=M) _ _)

theorem prime_iff_fixed : PrimeLimits ↔ Large FixedIdentity :=
  prime_decomposition_pnt.trans (and_iff_right large_two_values)

theorem prime_iff_reverse : PrimeLimits ↔ Large ReverseIdentity :=
  prime_iff_fixed.trans large_reverse

theorem from_fixed_identity (hc : PositiveComparison) (hf : Large FixedIdentity)
    (scan : Predecessors200) : ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_identity_pnt hc large_two_values hf scan

theorem from_reverse_identity (hc : PositiveComparison) (hr : Large ReverseIdentity)
    (scan : Predecessors200) : ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_fixed_identity hc (large_reverse.mpr hr) scan

#check Global366.PulsePNT.pnt
#check fixed_converges
#check fixed_negative
#check prime_iff_fixed
#check prime_iff_reverse
#check from_fixed_identity
#check from_reverse_identity

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms fixed_converges
#print axioms fixed_negative
#print axioms prime_iff_fixed
#print axioms prime_iff_reverse
#print axioms from_fixed_identity
#print axioms from_reverse_identity
