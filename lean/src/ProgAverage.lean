import ProgTest

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def oscilland {M : ℕ} (d : Pulse M) (s : ℕ → ℝ → Prop) (b : ℕ) (v : ℝ) :=
  mangoldtResponse M (tableBit s) b v * (1/v^2 * labelOsc d b v)

def centered {M : ℕ} (d : Pulse M) (s : ℕ → ℝ → Prop) (v : ℝ) :=
  avg M (fun b => oscilland d s b v)

/-- Integrability and convergence pass through the finite average over active labels. -/
theorem center_avg {M : ℕ} (d : Pulse M) (s : ℕ → ℝ → Prop)
    (hi : ∀ b ∈ Ico 1 M, ∀ R : ℝ, 1 ≤ R → IntegrableOn (oscilland d s b) (Set.Ico 1 R))
    (hc : ∀ b ∈ Ico 1 M, ∃ L : ℝ,
      Tendsto (fun R : ℝ => ∫ v in Set.Ico (1:ℝ) R, oscilland d s b v) atTop (𝓝 L)) :
    (∀ R : ℝ, 1 ≤ R → IntegrableOn (centered d s) (Set.Ico 1 R)) ∧
    ∃ L : ℝ, Tendsto (fun R : ℝ => ∫ v in Set.Ico (1:ℝ) R, centered d s v) atTop (𝓝 L) := by
  have h (R : ℝ) (hR : 1 ≤ R) :
      ∀ b ∈ Ico 1 M, Integrable (oscilland d s b) (volume.restrict (Set.Ico 1 R)) :=
    fun b hb => hi b hb R hR
  refine ⟨fun R hR => (integrable_finsetSum _ (h R hR)).div_const _, ?_⟩
  choose! L hL using hc
  refine ⟨avg M L, ?_⟩
  let f (R : ℝ) (b : ℕ) := ∫ v in Set.Ico (1:ℝ) R, oscilland d s b v
  apply (avg_tendsto f hL).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  unfold centered avg
  rw [integral_div, integral_finsetSum _ (h R hR)]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms oscilland
#print axioms centered
#print axioms center_avg
