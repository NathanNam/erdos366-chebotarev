import SinkSort

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

namespace Station
variable {cap : ℕ} (A : Station K M) (R : Request K cap) {X : ℝ}

theorem execute (hk : 0 < k) (hX : 192 ≤ X) (g : Aut K) (u : ℝ) (n t : ℕ)
    (ht : t+n ≤ 2*k) :
    runSink (A.state R k t X g u)
      ((List.range' t n).map (fun s => A.fresh R k s X g u)) =
    (A.state R k (t+n) X g u,
      (List.range' t n).map (fun s => A.emitted R k s X g u)) := by
  induction n generalizing t with
  | zero => simp [runSink]
  | succ n ih =>
    have he := A.compare_one R hk hX (show t < 2*k by omega) g u
    have h := ih (t+1) (by omega)
    simp only [List.range'_succ,List.map_cons,runSink,he.1,he.2,h,
      show t+1+n = t+n.succ by omega]

theorem outputs (hk : 0 < k) (hX : 192 ≤ X) (g : Aut K) (u : ℝ) :
    sinkResidue (A.state R k 0 X g u)
      ((List.range' 0 (2*k)).map (fun t => A.fresh R k t X g u)) =
    A.extn R.b X g u ::
      ((List.range' 0 (2*k)).map (fun t => A.emitted R k t X g u)) := by
  rw [sinkResidue,A.execute R hk hX g u (2*k) 0 (by omega),zero_add,A.ends]

theorem compared_gap (hk : 0 < k) (hX : 192 ≤ X) (ht : t < 2*k) (g : Aut K) (u : ℝ) :
    A.state R k t X g u - A.fresh R k t X g u = A.core (R.debit k t) g u := by
  have he := (A.compare_one R hk hX ht g u).2
  simp only [emitted,Pi.add_apply] at he
  omega

theorem spent (hk : 0 < k) (hX : 192 ≤ X) (g : Aut K) (u : ℝ) :
    (∑ t ∈ range (2*k), (A.state R k t X g u - A.fresh R k t X g u)) =
      A.core (fun i g => R.y i g - R.b i) g u := by
  exact (sum_congr rfl (fun _ ht => A.compared_gap R hk hX (mem_range.mp ht) g u)).trans
    (A.total_excess R hk g u)

end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.outputs
#print axioms Station.spent
