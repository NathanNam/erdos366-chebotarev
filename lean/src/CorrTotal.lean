import CorrFinite
import CorrCov
import CorrCut

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

variable {X Y : Profile ℕ}

def totalArch (M : ℕ) (X Y : Profile ℕ) : ℝ := physicalArch M X Y / 2 + zeroCov M X Y

theorem arch_exact (hX : TableStep M D X) (hY : TableStep M D Y) :
    archPart M D X Y = totalArch M X Y := by
  rw [archPart,totalArch,table_arch hX hY,cov_eq hX hY]

theorem arch_two {R : ℝ} (d e : Pulse M) (hd : TableStep M D (pulseTable d R))
    (he : TableStep M D (pulseTable e R)) :
    archPart M D (pulseTable d R) (pulseTable e R) =
      totalArch M (trim R (fullPulse d)) (trim R (fullPulse e)) := by
  rw [trim_pulse,trim_pulse,arch_exact hd he]

theorem arch_fixed {R : ℝ} (hR : 192 ≤ R) (d : Pulse M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) (hd : TableStep M D (pulseTable d R))
    (hs : TableStep M D (tableBit s)) :
    archPart M D (pulseTable d R) (tableBit s) =
      totalArch M (trim R (fullPulse d)) (trim R (tableBit s)) := by
  rw [trim_pulse,← arch_exact hd (trim_test_step s hg hR hs)]
  unfold archPart
  congr 1
  · unfold tableArch avg
    refine congrArg (fun x : ℝ => x / ((M:ℝ)-1) / 2) (sum_congr rfl fun a ha => ?_)
    simp only [trim_test_grid s hg hR D a ha]
  · unfold covPart
    refine congrArg (fun z : ℝ => Real.log M / 2 * z) ?_
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v _
    have e : ∀ a ∈ Ico 1 M, trim R (tableBit s) a v = tableBit s a v :=
      fun a ha => trim_test s hg hR a ha v
    have H (f : ℕ → ℕ → ℝ) :
        avg M (fun a => f a (trim R (tableBit s) a v)) =
        avg M (fun a => f a (tableBit s a v)) := by
      unfold avg
      refine congrArg (fun x : ℝ => x / ((M:ℝ)-1)) (sum_congr rfl fun a ha => ?_)
      simp only [e a ha]
    unfold tableSample
    simp only [H (fun a b => (pulseTable d R a v:ℝ) * (b:ℝ)),H (fun _ b => (b:ℝ))]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms arch_exact
#print axioms arch_two
#print axioms arch_fixed
