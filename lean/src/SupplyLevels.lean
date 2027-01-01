import SupplyBalance

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

open Station
namespace Batch
variable {T : Slots K M} {I J : Type} [Fintype I] [Fintype J]
   {r n j m a z : ℕ} {x y : K} {C B H : ℝ} {Y : ℕ → ℝ}
   (W : Batch T I J (copies r))

open RealLocal

/-- A necessary test for any proposed block schedule. Neither the cutoff,
the tree nor the interpolation steps occur in the resulting equality. -/
theorem levels (hk : 0 < k) (hX : 192 ≤ X) (F : W.Layout hk X x y n)
    (g : Aut K) (u : ℝ) (hu : 0 < u) (b : ℕ) (hb : 0 < b) :
    (∑ i, if b ≤ W.delivered i g u then (1:ℝ) else 0) =
    (∑ i : Fin (n+1), if b ≤ Orders.order n (orderAt (1/u))
      (Trace.cut 192 u).toNat i.val then (1:ℝ) else 0) +
      (∑ j, if b ≤ W.displaced j g u then (1:ℝ) else 0) := by
  have h := W.transaction hk hX (fun z => if b ≤ z then (1:ℤ) else 0) g u
  rw [(W.sheet hk).count] at h
  have h' := congrArg (Int.cast (R:=ℝ)) h
  simp only [Int.cast_add,Int.cast_sum,apply_ite (Int.cast (R:=ℝ)),Int.cast_one,Int.cast_zero] at h'
  let D := F.rows.basis g u hu b hb
  have he := level_count_of_span (fun p => (W.sheet hk).sourceOrders X p g u)
    (finalOrders (W.scalar k X) n g u) b
    (fun p => F.rows.packetRows p.val) (fun a => F.rows.finalRows g u a.val)
    D.independent D.independent_new D.span_eq
  simp only [Fintype.sum_sum_type,finalOrders,Sum.elim_inl,Sum.elim_inr] at he h'
  rw [he,add_right_comm] at h'
  exact (add_right_cancel h').symm

end Batch

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Batch.levels
