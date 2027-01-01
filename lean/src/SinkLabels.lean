import SinkAligned
import SinkCluster

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

namespace Station
variable {cap : ℕ} (A : Station K M) (R : Request K cap) {X : ℝ}


variable [IsGalois ℚ K]

/-- Make a high/low request with the same endpoints, using an arbitrary
choice for each connected component of the automorphism graph. -/
def assigned (f : Region K → Bool) : Request K cap :=
  { R with
    y := fun i g => if f (owner g) then R.h i else R.l i
    low := fun i g => by split; exact R.ordered i; exact le_rfl
    high := fun i g => by split; exact le_rfl; exact R.ordered i }

theorem component_loss (f : Region K → Bool) (hk : 0 < k) (hX : 192 ≤ X) (ht : t < 2*k)
    {g d : Aut K} {u v : ℝ} {i j : Port} (hi : A.hit i g u) (hj : A.hit j d v)
    (hd : d = g ∨ edge g d) :
    pairLoss (A.state (assigned R f) k t X g u) (A.fresh (assigned R f) k t X g u)
      (A.state (assigned R f) k t X d v) (A.fresh (assigned R f) k t X d v) = 0 := by
  have he : owner d = owner g := by
    rcases hd with rfl | ⟨φ,rfl⟩
    · rfl
    · exact owner_partner φ g
  apply A.core_loss _ hk hX ht hi hj
  simp only [Aligned,assigned,he]
  cases f (owner g) <;> simp

end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.component_loss
