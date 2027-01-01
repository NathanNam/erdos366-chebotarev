import LevelClipPair
import BreakArch
import GridTrace

/-! Evaluate the sum of all ordered reflected coefficients for the
actual mark on the quarter grid using the existing mesh invariance. -/
namespace Global366.LevelClip
open Finset SlotEnergy SlotEnergy.Component.Interlace SlotEnergy.Component.Splice.Cross
open SlotEnergy.Component.Splice.Cross.Tail
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def bands : Mesh where
  N := 3
  z := markGrid
  M := 3
  positive := by norm_num [markGrid]
  increasing := markGrid_increasing
  covers := by norm_num [markGrid]

def weight (u : ℝ) : ℝ := orderAt (1/u)

def table (m : ℕ) := traceSpec ⟨grid.z m,grid_pos m⟩

theorem weight_grid : Ends.On grid weight := by
  refine ⟨fun m _ u hu => congrArg Nat.cast (grid_order m u hu),?_⟩
  intro u hu h
  have hx : orderAt (1/u) = 0 := by
    by_contra hn
    obtain ⟨ha,hb⟩ := (Trace.order_support hu).mp hn
    apply h
    rw [show grid.z 0 = 1 by norm_num [grid],show grid.z grid.N = 192 by norm_num [grid]]
    exact ⟨ha,hb.trans (by norm_num)⟩
  rw [weight,hx,Nat.cast_zero]

theorem weight_bands : Ends.On bands weight :=
  step_labels (D:=bands) (q:=mark ℚ) (mark_arch_profile ℚ) 1

theorem reflect_sum (D : Mesh) :
    (∑ l ∈ range D.N, ∑ m ∈ range D.N,
      gridReflect D.z (weight ∘ D.z) (weight ∘ D.z) l m) =
        Ends.square D weight weight Ends.reflected := by
  rw [Ends.square_sum]
  exact sum_congr rfl fun _ hl => sum_congr rfl fun _ hm =>
    Ends.reflect_block weight weight (mem_range.mp hl) (mem_range.mp hm)

theorem bands_D : Ends.square bands weight weight Ends.reflected = Dsource := by
  rw [← reflect_sum]
  norm_num [bands,weight,gridReflect,cellLeft,cellRight,Finset.sum_range_succ,markGrid,
    orderAt,Dsource]
  ring

theorem grid_D :
    (∑ l ∈ range grid.N, ∑ m ∈ range grid.N,
      gridReflect grid.z (weight ∘ grid.z) (weight ∘ grid.z) l m) = Dsource := by
  rw [reflect_sum,Ends.square_invariant weight_grid weight_bands weight_grid weight_bands,bands_D]

end
end Global366.LevelClip
open Global366.LevelClip
#print axioms weight_grid
#print axioms weight_bands
#print axioms reflect_sum
#print axioms bands_D
#print axioms grid_D
