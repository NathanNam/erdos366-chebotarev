import SupplyBudget
import ReflectPairs

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

open Station
namespace Batch
variable [IsGalois ℚ K] {T : Slots K M} {I J : Type} [Fintype I] [Fintype J]
   {r n j m a z : ℕ} {x y : K} {C B H : ℝ} {Y : ℕ → ℝ}
   (W : Batch T I J (copies r))

variable (hk : 0 < k) (hr : 0 < r) (hP : 1 ≤ Fintype.card (Incoming I J k))
  (hY : ∀ l, 192 ≤ Y l) (F : ∀ l, W.Layout hk (Y l) x y n)

theorem family
    (hn : 0 < n) (hz : 1 ≤ z) (ht : copies r ≤ z*n)
    (ha : Fintype.card I + Fintype.card J ≤ a * Module.finrank ℚ K * j * (n+1))
    (h : Reflection.SidePairs T) (hy : Tendsto Y atTop atTop)
    (hb : 0 ≤ B) (hs : ∀ {L : Type} [Fintype L] (b : L → Bits K),
      grid.value (stack b) ≤ B * (Fintype.card L:ℝ)^2)
    (approx : ∀ N : ℕ, ∃ l ≥ N, Approximable (W.sequence hk hr hP hY F l) H m)
    (arch : Under (fun l => archError (W.sequence hk hr hP hY F l).build.data (target K n))
      (archRate C j M n) (cubic K n)) :
    CarryFamily T x y C ((6*(a:ℝ))*(B*(2*(z:ℝ))^2)) H
      (14*k*a*Module.finrank ℚ K*j) (6113*z) z m j k n := by
  refine ⟨Incoming I J k,Remaining I J k,inferInstance,inferInstance,r,tailDepth r,
    W.sequence hk hr hP hY F,Y,(W.sheet hk).s,(W.sheet hk).d,
    hr,linear_count hk hn ha,?_,ht,hy,hY,(fun l => (mesh_spec T (hY l)).1),
    (fun l => (mesh_spec T (hY l)).2.1),(fun _ => rfl),(fun _ => rfl),approx,
    W.residue_bound hk hr hP hY F hn hz ht ha ((Reflection.null_iff_side T).mpr h)
      hy hb hs,arch⟩
  exact (tree_small hr).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ht)

end Batch

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Batch.family
