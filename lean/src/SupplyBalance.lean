import SupplyInputs
import SupplyInventory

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

def delivered (i : I) := (W.source i).requested (W.ask i)
def displaced (j : J) := (W.sink j).core (W.take j).y

omit [Fintype I] [Fintype J] in
theorem initial_displaced (hk : 0 < k) (j : J) (g : Aut K) (u : ℝ) :
    (W.sink j).state (W.take j) k 0 X g u = W.displaced j g u := by
  have hb : (W.take j).b = fun _ => 0 := funext (W.empty j)
  have hc : (W.take j).gap k 0 = (W.take j).y := by
    funext i d
    rw [(W.take j).initial hk,W.empty,Nat.sub_zero]
  simp [state,hb,hc,extn,displaced]

theorem transaction (hk : 0 < k) (hX : 192 ≤ X) (F : ℕ → ℤ) (g : Aut K) (u : ℝ) :
    (∑ p, F (counts ((W.sheet hk).matrix X) p g u)) + (∑ j, F (W.displaced j g u)) =
      (∑ i, F (W.delivered i g u)) + ∑ a, F (W.scalar k X a g u) := by
  have hi (i : I) :
      (∑ a : Issued k, F ((W.sheet hk).sourceOrders X (.inl (i,a)) g u)) =
      F (W.delivered i g u) + ∑ b : Bool, ∑ v : Line k,
        F (W.scalar k X (.inl (i,b),v) g u) :=
    (W.source i).source_conservation (W.ask i) F hk hX g u

  have hj (j : J) : F (W.displaced j g u) +
      (∑ t : Fin (2*k), F ((W.sheet hk).sourceOrders X (.inr (j,t)) g u)) =
      ∑ v : Line k, F (W.scalar k X (.inr j,v) g u) := by
    have hc := (W.sink j).sink_conservation F (W.take j) hk hX g u
    rw [W.initial_displaced hk] at hc
    refine Eq.trans ?_ hc
    refine congrArg (F (W.displaced j g u) + ·) (sum_congr rfl fun t _ => ?_)
    exact congrArg (fun q : Prof K => F (q g u))
      ((W.sink j).packet_fresh (W.take j) hk t.val X)
  rw [(W.sheet hk).count,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hu := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => hi i)
  have hv := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => hj j)
  rw [sum_add_distrib] at hu hv
  linarith only [hu,hv]
end Batch

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Batch.initial_displaced
#print axioms Batch.transaction
