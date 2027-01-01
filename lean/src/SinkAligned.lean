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

/-- On interacting slots in a variable pair the labels agree. A fixed
slot can pair with either label. -/
def Aligned (i : Port) (g : Aut K) (j : Port) (d : Aut K) :=
  R.h i = R.l i ∨ R.h j = R.l j ∨
  (R.y i g = R.h i ∧ R.y j d = R.h j) ∨ (R.y i g = R.l i ∧ R.y j d = R.l j)

theorem core_loss (hk : 0 < k) (hX : 192 ≤ X) (ht : t < 2*k)
    {g d : Aut K} {u v : ℝ} {i j : Port} (hi : A.hit i g u) (hj : A.hit j d v)
    (hh : Aligned R i g j d) :
    pairLoss (A.state R k t X g u) (A.fresh R k t X g u)
      (A.state R k t X d v) (A.fresh R k t X d v) = 0 := by
  have he : (A.state R k t X g u ≤ A.fresh R k t X g u ∧
      A.state R k t X d v ≤ A.fresh R k t X d v) ∨
      (A.fresh R k t X g u ≤ A.state R k t X g u ∧
      A.fresh R k t X d v ≤ A.state R k t X d v) := by
    simp only [A.state_on R hk hX _ hi,A.state_on R hk hX _ hj,fresh,extn_on hX hi,extn_on hX hj]
    have hi' := (R.progress hk ht i g).1
    have hj' := (R.progress hk ht j d).1
    have hi₁ := R.low i g
    have hj₁ := R.low j d
    by_cases ha : t < k
    · have hl (x : Port) : R.l x ≤ R.next k (t+1) x := by
        rw [Request.next,front hk (R.above x) ha]
        exact (ramp_bounds hk (R.ordered x) _).1
      have hi₂ := hl i
      have hj₂ := hl j
      have hi₃ : R.next k t i ≤ R.h i := (R.between hk t).2 i
      have hj₃ : R.next k t j ≤ R.h j := (R.between hk t).2 j
      simp only [min_le_iff, le_min_iff]
      rcases hh with h|h|⟨h,e⟩|⟨h,e⟩ <;> omega
    · have hl (x : Port) : R.next k (t+1) x ≤ R.l x := by
        rw [Request.next,back (by omega)]
        exact (ramp_bounds hk (R.above x) _).2
      exact Or.inr ⟨le_min ((hl i).trans hi₁) hi',le_min ((hl j).trans hj₁) hj'⟩
  rcases he with ⟨a,b⟩|⟨a,b⟩
  · exact pairLoss_exterior (by exact_mod_cast a) (by exact_mod_cast b)
  · unfold pairLoss
    rw [min_eq_right (by exact_mod_cast a),max_eq_left (by exact_mod_cast a),
        min_eq_right (by exact_mod_cast b),max_eq_left (by exact_mod_cast b),add_comm,sub_self]
end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.core_loss
