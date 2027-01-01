import SupplyGrid
import SupplyFamily
import ExteriorFixes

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

open Sink.Exterior Reflection
variable {b : ℕ}

/-- The compact contribution sees no shifted extensions or scalar sorting. -/
def coreRate (C : ℝ) (j n : ℕ) : ℝ := C * (1/(n:ℝ) + 1/(2*(j:ℝ)))^2

theorem from_grid (hk : 0 < k) (hr : 0 < r) (hP : 1 ≤ Fintype.card (Incoming I J k))
    (hX : 192 ≤ X) (F : W.Layout hk X x y n)
    (hu : Legal W) (hM : 385 ≤ (M:ℝ)) (hf : (fixes T).card ≤ b)
    (ht : copies r ≤ z*n) (hn : 0 < n)
    (ha : Fintype.card I + Fintype.card J ≤ a * Module.finrank ℚ K * j * (n+1))
    (hc : 0 ≤ C) (he : W.coreCost n ≤ coreRate C j n * cubic K n) :
    archError (W.made hk hr hP hX F).build.data (target K n) ≤
      archRate (C + Sink.Exterior.charge b z * a) j M n * cubic K n := by
  rw [W.arch_split]
  refine (add_le_add he (sum_line W hu hk hX hM (mesh_spec T hX).2.2 hf ht hn ha)).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold cubic; positivity)
  unfold coreRate
  have hq : 0 ≤ Sink.Exterior.charge b z * (a:ℝ) := by unfold Sink.Exterior.charge; positivity
  unfold archRate
  rw [mul_add (C + Sink.Exterior.charge b z * a),add_comm (C * _)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (by positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hq) (sq_nonneg _))

end Batch

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Batch.from_grid
