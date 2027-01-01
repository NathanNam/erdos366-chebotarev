import SupplyBatch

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

variable (hk : 0 < k)
def meshAt (T : Slots K M) (X : ℝ) (hX : 192 ≤ X) :=
  (all_mesh T hX).choose

omit [IsGalois ℚ K] in
theorem mesh_spec (T : Slots K M) (hX : 192 ≤ X) :
    (meshAt T X hX).z 0 = 1 ∧ (meshAt T X hX).z (meshAt T X hX).N = X ∧
    ∀ A : Station K M, A.T = T → A.Supports (meshAt T X hX) X :=
  (all_mesh T hX).choose_spec

abbrev Layout (X : ℝ) (x y : K) (n : ℕ) :=
  Plan x y n ((W.sheet hk).sourceOrders X) (W.scalar k X)

def made (hr : 0 < r) (hP : 1 ≤ Fintype.card (Incoming I J k)) (hX : 192 ≤ X)
    (F : W.Layout hk X x y n) :
    Inputs x y (Incoming I J k) (Remaining I J k) (Leaves r (tailDepth r)) n :=
  (W.sheet hk).inputs hr hP X (meshAt T X hX)
    (fun i => (mesh_spec T hX).2.2 _ (W.start_label i)) (W.scalar k X)
    (W.row_step (mesh_spec T hX).2.2) F

omit [IsGalois ℚ K] in
theorem made_count (hr : 0 < r) (hP : 1 ≤ Fintype.card (Incoming I J k)) (hX : 192 ≤ X)
    (F : W.Layout hk X x y n) (p : Incoming I J k) :
    counts (W.made hk hr hP hX F).marked p =
      (W.startSite p).readPacket (W.pattern hk p) X :=
  congrFun ((W.sheet hk).count X) p
end Batch

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Batch.mesh_spec
#print axioms Batch.made_count
