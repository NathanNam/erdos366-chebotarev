import SinkSort
import ForeignArch

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

namespace Station
variable {cap : ℕ} (A : Station K M) (R : Request K cap) {X : ℝ}

theorem extn_le (q : Port → ℕ) (hq : ∀ i, q i ≤ cap) (X : ℝ) (g : Aut K) (u : ℝ) :
    A.extn q X g u ≤ 1528*cap := by
  rw [extn]
  apply le_trans (b:=∑ _i : Port, cap)
  · refine sum_le_sum fun i _ => ?_
    have hw : A.T.wave (A.pulse i) X g u ≤ 1 := A.T.fill_binary (some (A.pulse i)) X g u
    exact (Nat.mul_le_mul_left _ hw).trans (by rw [Nat.mul_one]; exact hq i)
  · rw [sum_const,card_univ,show Fintype.card Port = 1528 by
      rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin],smul_eq_mul]

theorem mixed_loss (hk : 0 < k) (hX : 192 ≤ X)
    {g d : Aut K} {u v : ℝ} {i : Port} (hi : A.hit i g u) (hv : ∀ j, ¬ A.hit j d v)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    (∑ t ∈ range (2*k), κ * pairLoss (A.state R k t X g u) (A.fresh R k t X g u)
      (A.state R k t X d v) (A.fresh R k t X d v)) ≤ κ * (R.y i g * (1528*cap:ℝ)) := by
  rw [← A.starts R hk hX hi]
  refine sink_pair_bound (fun t => A.state R k t X g u) (fun t => A.fresh R k t X g u)
    (fun t => A.state R k t X d v) (fun t => A.fresh R k t X d v) _ hκ
    (by positivity) (Nat.cast_nonneg _) ?_ ?_
  · intro t ht
    rw [← (A.compare_one R hk hX ht g u).1,Nat.cast_min]
  · intro t _
    have he := extn_mono (A:=A) (R.between hk (t+1)).1 X d v
    have hf := A.extn_le (R.next k (t+1)) (fun j =>
      ((R.between hk (t+1)).2 j).trans (R.bound j)) X d v
    simp only [state,Pi.add_apply,core_off hv,add_zero,fresh]
    exact ⟨by exact_mod_cast he, (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast hf)⟩
end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.extn_le
#print axioms Station.mixed_loss
