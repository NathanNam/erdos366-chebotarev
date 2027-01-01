import ExteriorCombined
import SupplyBatch

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

namespace Exterior
open Station
variable [IsGalois ℚ K] (A : Station K M) (D : Mesh)

theorem sink_sum {cap : ℕ} (B : Request K cap) (hk : 0 < k) (hX : 192 ≤ X) :
    D.A (A.state B k 0 X) + (∑ t : Fin (2*k), D.A (A.fresh B k t.val X)) =
    (∑ v : Line k, D.A (A.rows B k v X)) + sinkLoss A D k X B := by
  have e (n : ℕ) (hn : n ≤ 2*k) :
      D.A (A.state B k 0 X) + (∑ t ∈ range n, D.A (A.fresh B k t X)) =
      D.A (A.state B k n X) + (∑ t ∈ range n, D.A (A.emitted B k t X)) +
        ∑ t ∈ range n, loss D (A.state B k t X) (A.fresh B k t X) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he := A.compare_one B hk hX (show n < 2*k from hn)
      have h1 : lower (A.state B k n X) (A.fresh B k n X) = A.state B k (n+1) X :=
        funext fun g => funext fun u => (he g u).1
      have h2 : upper (A.state B k n X) (A.fresh B k n X) = A.emitted B k n X :=
        funext fun g => funext fun u => (he g u).2
      rw [sum_range_succ,sum_range_succ,sum_range_succ,loss,h1,h2]
      linarith only [ih (by omega)]
  have hu := e (2*k) le_rfl
  rw [A.ends,← Fin.sum_univ_eq_sum_range (fun t => D.A (A.fresh B k t X)),
     ← Fin.sum_univ_eq_sum_range (fun t => D.A (A.emitted B k t X))] at hu
  rw [Fintype.sum_option]
  simpa only [rows,Option.elim,sinkLoss] using hu
end Exterior

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Exterior.sink_sum
