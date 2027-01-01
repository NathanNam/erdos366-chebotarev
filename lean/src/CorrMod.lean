import CorrPointRef

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def Modulus (X Y : Profile ℕ) (a b : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 192 ≤ R → ∀ u : ℝ, 0 < u → u ≤ 1 →
    |physical (trim R X) (trim R Y) a b u - physical (trim R X) (trim R Y) a b 1| ≤
      C * Real.sqrt (1-u)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms Modulus
