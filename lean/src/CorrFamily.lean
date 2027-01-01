import CorrLimit
import CorrWitnessPulse
import CorrWitnessTest

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch
open scoped Classical Topology Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {M : ℕ} {D : Mesh} {i j : ℕ}

theorem controlled_pulse (hm : 2 < M) (d : Pulse M) : Controlled M (fullPulse d) :=
  fun a _ => ⟨small_pulse d a,variation_pulse hm d a⟩

theorem controlled_test (s : ℕ → ℝ → Prop) (hs : TableStep M grid (tableBit s)) :
    Controlled M (tableBit s) :=
  fun _ ha => ⟨small_test s hs ha,variation_test s hs ha⟩

def ArchLimit (M : ℕ) (D : ℕ → Mesh) (x y : ℕ → Profile ℕ) (f g : Profile ℕ) : Prop :=
  Tendsto (fun n => archPart M (D n) (x n) (y n)) atTop (𝓝 (totalArch M f g))

theorem two_limit (hm : 2 < M) : OnTwo M (ArchLimit M) := by
  intro X D ht _hl _ha _hb d hd e he
  have h := total_limit (controlled_pulse hm d) (controlled_pulse hm e) (common_two hm d e)
  exact (h.comp ht).congr' (Eventually.of_forall fun n => (arch_two d e (hd n) (he n)).symm)

theorem fixed_limit (hm : 2 < M) : OnTest M (ArchLimit M) := by
  intro X D ht hl _ha _hb d hd s hg hs
  have h := total_limit (controlled_pulse hm d) (controlled_test s hg) (common_fixed hm d s hg)
  exact (h.comp ht).congr' (Eventually.of_forall fun n =>
    (arch_fixed (hl n) d s hg (hd n) (hs n)).symm)

theorem both_limits (hm : 2 < M) : OnTwo M (ArchLimit M) ∧ OnTest M (ArchLimit M) :=
  ⟨two_limit hm, fixed_limit hm⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms controlled_pulse
#print axioms controlled_test
#print axioms two_limit
#print axioms fixed_limit
#print axioms both_limits
