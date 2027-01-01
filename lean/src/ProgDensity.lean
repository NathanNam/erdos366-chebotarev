import ProgMass
import ProgLow
import ProgAverage

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

theorem density_split (d : Pulse M) (s : ℕ → ℝ → Prop) {v : ℝ} (hv : 1 ≤ v) :
    testDensity d s v = low d s v + centered d s v + meanKernel M (tableBit s) v / 2 := by
  let f (b : ℕ) := mangoldtResponse M (tableBit s) b v
  have he : centered d s v =
      avg M (fun b => (fullPulse d b v:ℝ) * f b) * (1/v^2) -
      avg M f * (1/v^2/2) := by
    rw [← avg_mul_right,← avg_mul_right,← avg_minus]
    apply avg_ext
    intro b _
    rw [oscilland,labelOsc_eq d b hv]
    unfold tableSample f
    ring
  rw [he,testDensity,density,low,meanKernel]
  unfold pairWith f
  ring

def meanCut (M : ℕ) (s : ℕ → ℝ → Prop) (R : ℝ) :=
  ∫ w in Set.Ico (1:ℝ) 192, Global366.PulsePNT.harmonic (R/w) *
    (avg M (tableSample (tableBit s) w) / w^2)

def lowValue (d : Pulse M) (s : ℕ → ℝ → Prop) :=
  ∫ v in Set.Ico (1:ℝ) 192, low d s v

def centerCut (d : Pulse M) (s : ℕ → ℝ → Prop) (R : ℝ) :=
  ∫ v in Set.Ico (1:ℝ) R, centered d s v

theorem cut_split [NeZero M] (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) {R : ℝ} (hR : 192 ≤ R)
    (hi : IntegrableOn (centered d s) (Set.Ico 1 R)) :
    (∫ v in Set.Ico (1:ℝ) R, testDensity d s v) =
      lowValue d s + centerCut d s R + meanCut M s R / 2 := by
  obtain ⟨h1,he⟩ := low_int hm hl d s hg hR
  obtain ⟨h2,hf⟩ := mean_change hm s hg hR
  have hat : Integrable (fun v => low d s v + centered d s v) (volume.restrict (Set.Ico 1 R)) :=
    h1.integrable.add hi
  rw [lowValue,centerCut,meanCut,← he,← hf,← integral_div,← integral_add h1 hi,
    ← integral_add hat (h2.integrable.div_const 2)]
  exact setIntegral_congr_fun measurableSet_Ico (fun _ hv => density_split d s hv.1)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms density_split
#print axioms meanCut
#print axioms lowValue
#print axioms centerCut
#print axioms cut_split
