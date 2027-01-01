import LevelClipKernel

/-! The reflected part of the one-mark schedule. Pair every cell with
all cells of the opposite class, including equal cell indices, using
the ordered kernel coefficient of gridReflect. -/
namespace Global366.LevelClip
open Finset SlotEnergy SlotEnergy.Component SlotEnergy.Component.Splice.Cross
open SlotEnergy.Component.Splice.Cross.Tail.Sink
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def ordered (n L H : ℕ) :=
  ∑ l ∈ range grid.N, ∑ m ∈ range grid.N,
    gridReflect grid.z (fun _ => 1) (fun _ => 1) l m *
      pairRound (table l) (table m) n L H

def scheduleCharge (n J : ℕ) :=
  ∑ i ∈ range J, ordered n (Interlace.mesh n J i) (Interlace.mesh n J (i+1))

variable {n L H J : ℕ}

theorem ordered_eq (he : Even n) (le : L ≤ H) (h : H ≤ n/2) :
    ordered n L H = Dsource * cost 1 1 (n/2) L H := by
  rw [← grid_D, sum_mul,cost_eq 1 1 le h]
  unfold ordered
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [pairRound_eq (p:=table l) (q:=table m) he rfl rfl le h]
  simp only [table,Interlace.traceSpec,gridReflect,reflectionSource,Function.comp_apply,weight]
  ring

theorem scheduleCharge_eq (he : Even n) (hj : 0 < J) :
    scheduleCharge n J = Dsource * total 1 1 n J := by
  unfold scheduleCharge total
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ordered_eq he (Interlace.mesh_mono n J (Nat.le_succ i)) ?_
  exact (Interlace.mesh_mono n J (mem_range.mp hi : i+1 ≤ J)).trans_eq (Interlace.mesh_end n J hj)

theorem scheduleCharge_bound (he : Even n) (hn : 0 < n) (hj : 0 < J) :
    scheduleCharge n J ≤ Batch.coreRate (Dsource/6) J n * (n:ℝ)^3 := by
  rw [scheduleCharge_eq he hj]
  have hD : 0 ≤ Dsource := Dsource_eq.symm ▸ Spectral93.dplus_nonneg
  refine (mul_le_mul_of_nonneg_left (total_bound (by norm_num) (by norm_num) hn hj) hD).trans ?_
  unfold Batch.coreRate
  exact le_of_eq (by ring)

theorem degree_scaled (K : Type) [Field K] [NumberField K] (he : Even n)
    (hn : 0 < n) (hj : 0 < J) :
    (Module.finrank ℚ K:ℝ) * scheduleCharge n J ≤
      Batch.coreRate (Dsource/6) J n * cubic K n := by
  refine (mul_le_mul_of_nonneg_left (scheduleCharge_bound he hn hj)
    (Nat.cast_nonneg (Module.finrank ℚ K))).trans ?_
  unfold cubic
  exact le_of_eq (by ring)

end
end Global366.LevelClip
open Global366.LevelClip
#print axioms ordered_eq
#print axioms scheduleCharge_eq
#print axioms scheduleCharge_bound
#print axioms degree_scaled
