import BandMass
import BandOscLimit
import BandPrimitiveMean

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open Filter Global366.PulsePNT
open scoped Topology

def centeredBand (d : Pulse M) (X : ℝ) :=
  PulsePNT.oscillation (fun t => avg M (tableSample (pulseTable d X) t)) X

theorem cut_oscillation (d : Pulse M) (X : ℝ) :
    centeredBand d X = PulsePNT.oscillation (fun t => avg M (tableSample (fullPulse d) t)) X := by
  unfold centeredBand PulsePNT.oscillation
  apply setIntegral_congr_fun measurableSet_Ico
  intro t ht
  simp only [avg,tableSample,full_agrees d ht.2]

theorem centered_limit (hm : 2 < M) (d : Pulse M) :
    ∃ L : ℝ, Tendsto (centeredBand d) atTop (𝓝 L) := by
  obtain ⟨L,hl⟩ := oscillation_limit (pulse_interval hm d) (pulse_primitive hm d)
  exact ⟨L, hl.congr' (Eventually.of_forall fun x => (cut_oscillation d x).symm)⟩

def restCore (d : Pulse M) (X : ℝ) :=
  tableB M (tableBit unitBand) * tableR M (pulseTable d X) + centeredBand d X

theorem restCore_limit (hm : 2 < M) (d : Pulse M) :
    ∃ L : ℝ, Tendsto (restCore d) atTop (𝓝 L) := by
  obtain ⟨L,hl⟩ := centered_limit hm d
  obtain ⟨R,hr⟩ := mass_converges d
  exact ⟨_,(hr.const_mul (tableB M (tableBit unitBand))).add hl⟩

theorem bandRest_eq (d : Pulse M) (D : Mesh) :
    bandRest M D (pulseTable d (D.z D.N)) =
      tableArch M D (pulseTable d (D.z D.N)) (tableBit unitBand) + restCore d (D.z D.N) := by
  simp only [bandRest,restCore,centeredBand,add_assoc]

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.cut_oscillation
#print axioms Reflection.centered_limit
#print axioms Reflection.restCore_limit
#print axioms Reflection.bandRest_eq
