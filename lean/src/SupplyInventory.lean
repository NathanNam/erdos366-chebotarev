import SupplyBatch
import SupplyConserve

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

namespace Station
variable (A : Station K M) (R : Ask K Z) (F : ℕ → ℤ)

theorem source_conservation (hk : 0 < k) (hX : 192 ≤ X) (g : Aut K) (u : ℝ) :
    (∑ t : Issued k, F (A.readPacket (R.issue hk t) X g u)) =
      F (A.requested R g u) + ∑ b : Bool, ∑ v : Line k, F (A.rows (R.surplus b) k v X g u) := by
  have he := A.sink_conservation F R.first hk hX g u
  have hf := A.sink_conservation F R.second hk hX g u
  have ha := count_sort F (A.seed Z g u) (A.extn R.H X g u)
  have hb := count_sort F (A.middle R g u) (A.feed R X g u)
  rw [(A.begin_pair R hk hX g u).1,(A.begin_pair R hk hX g u).2] at ha
  rw [(A.end_pair R hk hX g u).1,(A.end_pair R hk hX g u).2] at hb
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool]
  simp only [Fintype.sum_option,Ask.issue,packet_seed,packet_upper,packet_lower,
    packet_fresh,Ask.surplus,ite_true,Bool.false_eq_true,ite_false] at he hf ⊢
  linarith only [he,hf,ha,hb]

end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.source_conservation
