import SupplyLoss
import SupplyBalance
import ExteriorSum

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

open Sink.Exterior

def coreCost (n : ℕ) := (∑ i, grid.A (W.delivered i)) -
    (∑ j, grid.A (W.displaced j)) - target K n

theorem split_cost (hk : 0 < k) (hX : 192 ≤ X) {D : Mesh}
    (hd : ∀ A : Station K M, A.T = T → A.Supports D X) :
    (∑ p, D.A ((W.sheet hk).sourceOrders X p)) - (∑ a, D.A (W.scalar k X a)) - target K n =
      W.coreCost n + ∑ c, Sink.Exterior.line W D k X c := by
  have hi (i : I) :
      (∑ a : Issued k, D.A ((W.sheet hk).sourceOrders X (.inl (i,a)))) =
      grid.A (W.delivered i) + (∑ b : Bool, ∑ v : Line k,
        D.A (W.scalar k X (.inl (i,b),v))) + Sink.Exterior.line W D k X (.inl i) := by
    have hv : grid.Step (W.delivered i) := (W.source i).core_step (W.ask i).goal
    rw [mesh_arch hv ((hd _ (W.sourceT i)).compact _ hv)]
    exact source_sum (W.source i) D (W.ask i) hk hX
  have hj (j : J) : grid.A (W.displaced j) +
      (∑ t : Fin (2*k), D.A ((W.sheet hk).sourceOrders X (.inr (j,t)))) =
      (∑ v : Line k, D.A (W.scalar k X (.inr j,v))) + Sink.Exterior.line W D k X (.inr j) := by
    have hv : grid.Step (W.displaced j) := (W.sink j).core_step (W.take j).y
    rw [mesh_arch hv ((hd _ (W.sinkT j)).compact _ hv)]
    have hc := sink_sum (W.sink j) D (W.take j) hk hX
    have h0 : (W.sink j).state (W.take j) k 0 X = W.displaced j :=
      funext fun g => funext fun u => W.initial_displaced hk j g u
    rw [h0] at hc
    refine Eq.trans ?_ hc
    refine congrArg (D.A (W.displaced j) + ·) (sum_congr rfl fun t _ => ?_)
    exact congrArg D.A ((W.sink j).packet_fresh (W.take j) hk t.val X)

  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_prod_type,coreCost,
    Fintype.sum_sum_type]
  have hu := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => hi i)
  have hv := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => hj j)
  simp only [sum_add_distrib] at hu hv
  linarith only [hu,hv]

theorem arch_split (hk : 0 < k) (hr : 0 < r) (hP : 1 ≤ Fintype.card (Incoming I J k))
    (hX : 192 ≤ X) (F : W.Layout hk X x y n) :
    archError (W.made hk hr hP hX F).build.data (target K n) =
      W.coreCost n + ∑ c, Sink.Exterior.line W (meshAt T X hX) k X c := by
  change (∑ p, (meshAt T X hX).A (counts ((W.sheet hk).matrix X) p)) -
    (∑ v, (meshAt T X hX).A (W.scalar k X v)) - target K n = _
  rw [(W.sheet hk).count]
  exact W.split_cost hk hX (mesh_spec T hX).2.2
end Batch

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Batch.split_cost
#print axioms Batch.arch_split
