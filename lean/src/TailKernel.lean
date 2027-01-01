import TailBase
import TailMoment

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

/-- Subtract the same linear contribution in each active label. -/
def remainder (d : Pulse M) (b : ℕ) (v : ℝ) := H d b v - leading d * v

def centeredPair (d e : Pulse M) (v : ℝ) :=
  (pairWith M (fullPulse e) (remainder d) v +
    pairWith M (fullPulse d) (remainder e) v) / v^2 / 2

def twoArithmetic (d e : Pulse M) := -(∫ v in Set.Ioi (1:ℝ), centeredPair d e v)

def averageOver (d : Pulse M) (v : ℝ) := avg M (tableSample (fullPulse d) v)/v

theorem pair_sub (d e : Pulse M) (v : ℝ) :
    pairWith M (fullPulse e) (remainder d) v =
      pairWith M (fullPulse e) (H d) v -
      avg M (tableSample (fullPulse e) v) * (leading d * v) := by
  simp only [pairWith,remainder,mul_sub,avg_minus]
  rw [avg_mul_right]
  rfl

theorem kernel_formula (d e : Pulse M) (v : ℝ) (hv : 1 ≤ v) :
    centeredPair d e v = (twoDensity d e v - averageOver e v * leading d -
      averageOver d v * leading e)/2 := by
  have hp := zero_lt_one.trans_le hv
  rw [centeredPair,pair_sub,pair_sub,twoDensity,density,averageOver,averageOver]
  field_simp
  ring

theorem kernel_cut [NeZero M] (hm : M.Prime) (hl : 2 < M) (d e : Pulse M)
    {R : ℝ} (hR : 192 ≤ R) :
    IntegrableOn (centeredPair d e) (Set.Ico 1 R) ∧
    (∫ v in Set.Ico (1:ℝ) R, centeredPair d e v) =
      ((∫ v in Set.Ico (1:ℝ) R, twoDensity d e v) -
       tableB M (pulseTable e R) * leading d - tableB M (pulseTable d R) * leading e)/2 := by
  have hi := (finite_integrability hm hl d e hR).1
  have hd := (pulse_B_full hl d hR).1.integrable.mul_const (leading e)
  have he := (pulse_B_full hl e hR).1.integrable.mul_const (leading d)
  have hx : Set.EqOn (centeredPair d e) (fun v => (twoDensity d e v -
      averageOver e v * leading d - averageOver d v * leading e)/2) (Set.Ico 1 R) :=
    fun v hv => kernel_formula d e v hv.1
  refine ⟨IntegrableOn.congr_fun (((hi.integrable.sub' he).sub' hd).div_const 2)
    hx.symm measurableSet_Ico,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ico hx,integral_div]
  unfold averageOver
  rw [integral_sub (hi.integrable.sub' he) hd,integral_sub hi he,
    integral_mul_const,integral_mul_const,(pulse_B_full hl e hR).2,(pulse_B_full hl d hR).2]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms remainder
#print axioms centeredPair
#print axioms twoArithmetic
#print axioms averageOver
#print axioms pair_sub
#print axioms kernel_formula
#print axioms kernel_cut
