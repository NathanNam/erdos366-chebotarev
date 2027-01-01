import SupplyTelescope

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

namespace Exterior
open Station
variable [IsGalois ℚ K] (A : Station K M) (D : Mesh) (R : Ask K Z)

theorem source_sum (hk : 0 < k) (hX : 192 ≤ X) :
    (∑ t : Issued k, D.A (A.readPacket (R.issue hk t) X)) =
      D.A (A.requested R) + (∑ b : Bool, ∑ v : Line k, D.A (A.rows (R.surplus b) k v X))
        + sourceLoss A R D k X := by
  have he := sink_sum A D R.first hk hX
  have hf := sink_sum A D R.second hk hX
  have ha : lower (A.seed Z) (A.extn R.H X) = A.middle R :=
    funext fun g => funext fun u => (A.begin_pair R hk hX g u).1
  have hb : upper (A.seed Z) (A.extn R.H X) = A.state R.first k 0 X :=
    funext fun g => funext fun u => (A.begin_pair R hk hX g u).2
  have hc : lower (A.middle R) (A.feed R X) = A.requested R :=
    funext fun g => funext fun u => (A.end_pair R hk hX g u).1
  have hd : upper (A.middle R) (A.feed R X) = A.state R.second k 0 X :=
    funext fun g => funext fun u => (A.end_pair R hk hX g u).2
  rw [sourceLoss,loss,loss,ha,hb,hc,hd]
  rw [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool]
  simp only [Fintype.sum_option,Ask.issue,packet_seed,packet_lower,
    packet_fresh,Ask.surplus,ite_true,Bool.false_eq_true,ite_false] at he hf ⊢
  rw [A.packet_upper R X]
  linarith only [he,hf]
end Exterior

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Exterior.source_sum
