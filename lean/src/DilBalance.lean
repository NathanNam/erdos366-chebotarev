import DilLine
import DilLimit
import DilLeft

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} [NeZero M]

theorem right_limit (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) {b : ℝ} (hb : 1 < b) (hu : b < 2) :
    Tendsto (rightLine b d s) (𝓝[>] 0) (𝓝 (centerValue d s)) := by
  rw [center_at_one hm hl d s hg]
  have h := tendsto_finsetSum univ fun χ _ => right_component hm hl χ d s hg hb hu
  exact Complex.continuous_re.continuousAt.tendsto.comp h

def poleCost (d : Pulse M) (s : ℕ → ℝ → Prop) (η : ℝ) :=
  Real.exp η * (tableR M (tableBit s) * pulseB d +
    (testMoment M (tableBit s) + Real.eulerMascheroniConstant * tableR M (tableBit s))/2 -
    η * tableR M (tableBit s))

def shiftDefect (b : ℝ) (d : Pulse M) (s : ℕ → ℝ → Prop) (η : ℝ) :=
  rightLine b d s η - leftLine d s η - poleCost d s η

theorem shift_limit (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) {b : ℝ} (hb : 1 < b) (hu : b < 2) :
    Tendsto (shiftDefect b d s) (𝓝[>] 0)
      (𝓝 (-2 * (arithmeticValue d s - fixedTarget d s))) := by
  have hc : Continuous (poleCost d s) := by unfold poleCost; fun_prop
  have h := ((right_limit hm hl d s hg hb hu).sub (left_limit hm hl d s hg)).sub
    (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  have he := fixed_residual hm hl d hg
  unfold reverseArithmetic at he
  rw [show -2 * (arithmeticValue d s - fixedTarget d s) =
      centerValue d s - orientedValue M (tableBit s) (fullPulse d) - poleCost d s 0 from by
    simp only [poleCost,Real.exp_zero,one_mul,zero_mul,sub_zero]
    linear_combination -he]
  exact h

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms right_limit
#print axioms poleCost
#print axioms shiftDefect
#print axioms shift_limit
