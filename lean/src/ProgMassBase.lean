import ProgTest
import ProgTableInt
import ProgChar
import PulseMeshDisplacement

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {D : Mesh} {X Y : Profile ℕ}

open scoped ArithmeticFunction.vonMangoldt

def meanKernel (M : ℕ) (Y : Profile ℕ) (v : ℝ) :=
  avg M (fun b => mangoldtResponse M Y b v) / v^2

def meanDensity (M : ℕ) (Y : Profile ℕ) (w : ℝ) := avg M (tableSample Y w) / w^2

theorem column_mean (hm : M.Prime) (q : ℕ) (x : ℕ → ℝ) :
    avg M (fun b => column M q b x) = avg M x := by
  let : NeZero M := ⟨hm.ne_zero⟩
  have h := column_coeff hm 1 q x
  rw [primitive_principal,one_mul,coeff_principal hm,coeff_principal hm] at h
  exact Complex.ofReal_injective h

theorem meanDensity_int (hy : TableStep M grid Y) :
    IntegrableOn (meanDensity M Y) (Set.Ioi (0:ℝ)) := by
  have hi (a : ℕ) (ha : a ∈ Ico 1 M) := Mesh.intR (hy a ha) ()
  refine ((integrable_finsetSum _ hi).div_const ((M:ℝ)-1)).congr ?_
  filter_upwards with v
  simp only [meanDensity,avg,tableSample,← sum_div,div_right_comm _ (v^2)]

theorem meanDensity_off (hy : TableStep M grid Y) {w : ℝ} (hw : 0 < w)
    (ho : w ∉ Set.Ico (1:ℝ) 192) : meanDensity M Y w = 0 := by
  have hz (b : ℕ) (hb : b ∈ Ico 1 M) : tableSample Y w b = 0 := by
    have ho' : w ∉ Set.Ico (grid.z 0) (grid.z grid.N) := by
      rw [show grid.z 0 = 1 by norm_num [grid],show grid.z grid.N = 192 by norm_num [grid]]
      exact ho
    rw [tableSample,(hy b hb).off_grid () _ hw ho',Nat.cast_zero]
  rw [meanDensity,avg,sum_eq_zero hz,zero_div,zero_div]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms meanKernel
#print axioms meanDensity
#print axioms column_mean
#print axioms meanDensity_int
#print axioms meanDensity_off
