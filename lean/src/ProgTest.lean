import ProgDiv
import ProgBack

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open scoped ArithmeticFunction.vonMangoldt

def mangoldtResponse (M : ℕ) (Y : Profile ℕ) (b : ℕ) (v : ℝ) :=
  ∑ q ∈ range (⌊v⌋₊+1), Λ q * column M q b (tableSample Y (v/q))

/-- The fixed test on the low side has a finite prime weight independent of the mesh. -/
theorem response_test {M b : ℕ} {D : Mesh} (hm : M.Prime) (h : D.z 0 = 1)
    (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) (hb : b ∈ Ico 1 M)
    {v : ℝ} (hv : 0 < v) (he : v < D.z D.N) :
    response M D (tableBit s) b v = mangoldtResponse M (tableBit s) b v := by
  refine mesh_supported M h ((Nat.floor_le hv.le).trans_lt he) _ ?_
  intro q hq
  have hlt : v < (q:ℝ) := (Nat.floor_lt hv.le).mp hq
  have hp := hv.trans hlt
  have hz (a : ℕ) (ha : a ∈ Ico 1 M) :
      tableSample (tableBit s) (v / q) a = 0 := by
    rw [tableSample,(small_test s hg ha).2 _ (div_pos hv hp) ((div_lt_one hp).mpr hlt),
      Nat.cast_zero]
  by_cases hd : M ∣ q
  · rw [column,ite_eq_left hd,avg,sum_eq_zero hz,zero_div]
  · rw [column,ite_eq_right hd,hz _ (back_mem hm hd hb)]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms mangoldtResponse
#print axioms response_test
