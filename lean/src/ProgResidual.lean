import ProgValue

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

def scalarError (M : ℕ) (s : ℕ → ℝ → Prop) (R : ℝ) :=
  meanCut M s R - Real.log R * tableR M (tableBit s) -
    (-Real.eulerMascheroniConstant * tableR M (tableBit s) - testMoment M (tableBit s))

/-- A limit with the entire harmonic error removed holds without assuming PNT. -/
theorem corrected [NeZero M] (hm : M.Prime) (hl : 2 < M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) :
    Tendsto (fun R : ℝ => testPrime d s R + scalarError M s R / 4)
      atTop (𝓝 (arithmeticValue d s)) := by
  obtain ⟨hi,hc⟩ := centered_limit hm hl d hg
  have hB := (tendsto_nhds_limUnder (pulse_B_limit hl d)).mul_const (tableR M (tableBit s))
  have hR := (tendsto_nhds_limUnder (mass_converges d)).const_mul (tableB M (tableBit s))
  have hC := (tendsto_nhds_limUnder hc).const_add (lowValue d s)
  have hU := hC.add_const
    ((-Real.eulerMascheroniConstant * tableR M (tableBit s) - testMoment M (tableBit s))/2)
  apply (((hB.add hR).sub hU).div_const 2).congr'
  filter_upwards [eventually_ge_atTop (192:ℝ)] with R hR'
  rw [testPrime,normalized,cut_split hm hl d s hg hR' (hi R (by linarith)),scalarError,centerCut]
  ring

/-- For one fixed test the correction is the same for all pulses. -/
theorem difference [NeZero M] (hm : M.Prime) (hl : 2 < M)
    (d e : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) :
    Tendsto (fun R : ℝ => testPrime d s R - testPrime e s R) atTop
      (𝓝 (arithmeticValue d s - arithmeticValue e s)) := by
  apply ((corrected hm hl d s hg).sub (corrected hm hl e s hg)).congr'
  filter_upwards with R
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms scalarError
#print axioms corrected
#print axioms difference
