import CorrPointRef

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

def Variation (Y : Profile ℕ) (b : ℕ) : Prop :=
  ∃ W : ℝ → ℝ, ∃ C : ℝ, Monotone W ∧ (∀ v, v < 1 → W v = 0) ∧ 0 ≤ C ∧
    (∀ v : ℝ, 1 ≤ v → W v ≤ C*v) ∧ ∀ x y : ℝ, 0 < x → x ≤ y →
      |(Y b y : ℝ) - (Y b x : ℝ)| ≤ W y - W x

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms Variation
