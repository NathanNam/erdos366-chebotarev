import SinkRamp
import SinkSides

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {k t : ℕ}

/-- The high/low assignment may also take intermediate values here. -/
structure Request (K : Type) [Field K] [NumberField K] (cap : ℕ) where
  h : Port → ℕ
  l : Port → ℕ
  b : Port → ℕ
  y : Port → Aut K → ℕ
  above : b ≤ l
  low : ∀ i g, l i ≤ y i g
  high : ∀ i g, y i g ≤ h i
  ordered : l ≤ h
  bound : ∀ i, h i ≤ cap

namespace Request
variable {cap : ℕ} (R : Request K cap)
def next (k t : ℕ) (i : Port) := path k t (R.h i) (R.l i) (R.b i)
def gap (k t : ℕ) (i : Port) (g : Aut K) := min (R.y i g) (R.next k t i) - R.b i
def debit (k t : ℕ) (i : Port) (g : Aut K) := R.gap k t i g - R.gap k (t+1) i g

theorem between (hk : 0 < k) (t : ℕ) : R.b ≤ R.next k t ∧ R.next k t ≤ R.h := by
  have hp (i : Port) : R.b i ≤ R.next k t i ∧ R.next k t i ≤ R.h i := by
    unfold next path
    split
    · have he := ramp_bounds hk (R.ordered i) t
      exact ⟨(R.above i).trans he.1,he.2⟩
    · have he := ramp_bounds hk (R.above i) (t-k)
      exact ⟨he.1,he.2.trans (R.ordered i)⟩
  exact ⟨fun i => (hp i).1,fun i => (hp i).2⟩

theorem progress (hk : 0 < k) (ht : t < 2*k) (i : Port) (g : Aut K) :
    R.next k (t+1) i ≤ R.next k t i ∧
    R.gap k (t+1) i g ≤ R.gap k t i g ∧
    R.debit k t i g ≤ cap/k + 1 := by
  have h := path_drop hk (R.above i) (R.ordered i) ht
  have : R.h i/k ≤ cap/k := Nat.div_le_div_right (R.bound i)
  unfold debit gap next
  omega

theorem initial (hk : 0 < k) (i : Port) (g : Aut K) :
    R.gap k 0 i g = R.y i g - R.b i := by
  rw [gap,next,path_start hk (R.ordered i),min_eq_left (R.high i g)]

theorem last (k : ℕ) (i : Port) (g : Aut K) : R.gap k (2*k) i g = 0 := by
  have h := (R.above i).trans (R.low i g)
  rw [gap,next,path_end,min_eq_right h,Nat.sub_self]

theorem paid (hk : 0 < k) (i : Port) (g : Aut K) :
    (∑ t ∈ range (2*k), R.debit k t i g) = R.y i g - R.b i := by
  have hp (a : ℕ) (ha : a ≤ 2*k) :
      (∑ t ∈ range a, R.debit k t i g) + R.gap k a i g = R.gap k 0 i g := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hd := (R.progress hk ha i g).2.1
      have hw := ih (by omega)
      rw [sum_range_succ,debit]
      omega
  simpa only [R.last,add_zero,R.initial hk] using hp (2*k) le_rfl

theorem before_turn (hk : 0 < k) (ht : t ≤ k) (i : Port) (g : Aut K) :
    R.b i + R.gap k t i g =
      if R.y i g = R.l i then R.l i else min (R.y i g) (R.next k t i) := by
  have hm : R.l i ≤ R.next k t i := by
    rw [next,front hk (R.above i) ht]
    exact (ramp_bounds hk (R.ordered i) t).1
  have hb := R.above i
  have hy := R.low i g
  rw [gap,Nat.add_sub_of_le (le_min (hb.trans hy) (hb.trans hm))]
  by_cases he : R.y i g = R.l i
  · rw [ite_eq_left he,he,min_eq_left hm]
  · rw [ite_eq_right he]

theorem after_turn (hk : 0 < k) (ht : k ≤ t) (i : Port) (g : Aut K) :
    R.b i + R.gap k t i g = R.next k t i := by
  have hy := R.low i g
  have he := ramp_bounds hk (R.above i) (t-k)
  unfold gap next
  rw [back ht]
  omega
end Request

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Request.progress
#print axioms Request.before_turn
#print axioms Request.after_turn
#print axioms Request.paid
