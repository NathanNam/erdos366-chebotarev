import PadSupplyList

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {K : Type} [Field K] [NumberField K] {M : ℕ}
namespace Station

variable (A : Station K M) (r t : ℕ)

def packet (ht : 4*764*copies r ≤ 2^t) (q : Port → ℕ)
    (mask : Port → Aut K → Prop) (X : ℝ) : Marks K Unit (Leaves r t) :=
  marks (fun _ => (A.coreBit mask).val) (A.T.bits (fun _ => A.padded r t ht q) X)

variable (ht : 4*764*copies r ≤ 2^t) (q : Port → ℕ)

theorem packet_count (hq : ∀ i, q i ≤ 2*copies r)
    (mask : Port → Aut K → Prop) (X : ℝ) :
    counts (A.packet r t ht q mask X) () =
      A.extn q X + A.core (fun i g => if mask i g then copies r else 0) := by
  rw [packet,marked_count,bits_combined,A.padded_total r t ht q hq,A.coreBit_count,add_comm]

theorem packet_step (mask : Port → Aut K → Prop) {D : Mesh} {X : ℝ}
    (h : A.Supports D X) (l : Leaves r t) :
    D.Step (indicator (A.packet r t ht q mask X) () l) := by
  cases l with
  | inl _ => exact h.compact _ (A.coreBit mask).property.1
  | inr a =>
    change D.Step (indicator (A.T.bits (fun _ : Unit => A.padded r t ht q) X) () a)
    rw [A.T.indicator_bits]
    exact A.padded_step r t ht q h a

theorem packet_empty (hq : ∀ i, q i ≤ 2*copies r) (X : ℝ) :
    counts (A.packet r t ht q (fun _ _ => False) X) () = A.extn q X := by
  rw [A.packet_count r t ht q hq]
  funext g u
  simp [core]

end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.packet_count
#print axioms Station.packet_step
#print axioms Station.packet_empty
