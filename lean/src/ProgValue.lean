import ProgDensity
import ProgBM
import ProgNecessary
import ProgUniform
import ProgOsc

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Global366.PulsePNT
variable {M : ℕ}

def pulseB (d : Pulse M) := limUnder atTop
  (fun R : ℝ => tableB M (pulseTable d R) - Real.log R / 2)

def pulseR (d : Pulse M) := limUnder atTop (fun R : ℝ => tableR M (pulseTable d R))

def centerValue (d : Pulse M) (s : ℕ → ℝ → Prop) := limUnder atTop (centerCut d s)

def arithmeticValue (d : Pulse M) (s : ℕ → ℝ → Prop) :=
  (pulseB d * tableR M (tableBit s) + tableB M (tableBit s) * pulseR d -
    (lowValue d s + centerValue d s +
    (-Real.eulerMascheroniConstant * tableR M (tableBit s) - testMoment M (tableBit s))/2))/2

theorem actual_limit [NeZero M] (hm : M.Prime) (hl : 2 < M) (h : ScalarInput)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) :
    Tendsto (testPrime d s) atTop (𝓝 (arithmeticValue d s)) := by
  obtain ⟨hi,hc⟩ := centered_limit hm hl d hg
  have hB := (tendsto_nhds_limUnder (pulse_B_limit hl d)).mul_const (tableR M (tableBit s))
  have hR := (tendsto_nhds_limUnder (mass_converges d)).const_mul (tableB M (tableBit s))
  have hC := (tendsto_nhds_limUnder hc).const_add (lowValue d s)
  have hU := (test_uniform h s hg).div_const 2
  apply (((hB.add hR).sub (hC.add hU)).div_const 2).congr'
  filter_upwards [eventually_ge_atTop (192:ℝ)] with R hR'
  rw [testPrime,normalized,cut_split hm hl d s hg hR' (hi R (by linarith))]
  unfold centerCut meanCut
  ring

def AllConverge (M : ℕ) : Prop :=
  ∀ (d : Pulse M) (s : ℕ → ℝ → Prop), TableStep M grid (tableBit s) →
    ∃ L : ℝ, Tendsto (testPrime d s) atTop (𝓝 L)

theorem existence_iff (hm : M.Prime) (hl : 2 < M) :
    AllConverge M ↔ ScalarInput := by
  let : NeZero M := ⟨hm.ne_zero⟩
  exact ⟨necessary hm hl,fun h d s hg => ⟨_,actual_limit hm hl h d s hg⟩⟩

theorem existence_iff_pnt (hm : M.Prime) (hl : 2 < M) :
    AllConverge M ↔ PNT := (existence_iff hm hl).trans scalar_iff_pnt

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms pulseB
#print axioms pulseR
#print axioms centerValue
#print axioms arithmeticValue
#print axioms actual_limit
#print axioms AllConverge
#print axioms existence_iff
#print axioms existence_iff_pnt
