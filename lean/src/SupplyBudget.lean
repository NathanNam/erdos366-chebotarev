import SupplyInputs
import SupplyCount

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
def sequence (l : ℕ) := W.made hk hr hP (hY l) (F l)

/-- The residue coefficient has no dependence on the number of interpolation
steps. The two auxiliary budgets a and z must be chosen before k. -/
theorem residue_bound
    (hn : 0 < n) (hz : 1 ≤ z) (ht : copies r ≤ z*n)
    (ha : Fintype.card I + Fintype.card J ≤ a * Module.finrank ℚ K * j * (n+1))
    (h : NullPairs T) (hy : Tendsto Y atTop atTop)
    (hb : 0 ≤ B) (hs : ∀ {L : Type} [Fintype L] (b : L → Bits K),
      grid.value (stack b) ≤ B * (Fintype.card L:ℝ)^2) :
    Under (fun l => residue (W.sequence hk hr hP hY F l).build.data
        (Module.finrank ℚ K) (fieldDisc K))
      (residueRate ((6*(a:ℝ))*(B*(2*(z:ℝ))^2)) j k n) (cubic K n) := by
  have hu : 1 ≤ 2*(z:ℝ) := by exact_mod_cast (show 1 ≤ 2*z by omega)
  have hc : (↑(2*copies r):ℝ) ≤ 2*(z:ℝ)*n := by
    exact_mod_cast (show 2*copies r ≤ 2*z*n by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ht)
  refine into_residue h (W.sequence hk hr hP hY F) hy hY
    (fun l => (mesh_spec T (hY l)).1) (fun l => (mesh_spec T (hY l)).2.1)
    (fun s => W.site s.1) (fun s => W.job s.1) (fun s => s.2)
    (fun s => W.site_label s.1) ?_ (fun _ _ => rfl) hb hs hn hk (scalar_count hk ha) hu hc
  exact fun l s => (mesh_spec T (hY l)).2.2 _ (W.site_label s.1)
end Batch

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Batch.residue_bound
