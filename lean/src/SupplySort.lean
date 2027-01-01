import SupplyAsk

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

namespace Station
variable (A : Station K M) (R : Ask K Z)

def seed (Z : ℕ) := A.core (fun _ _ => Z)
def feed (X : ℝ) := A.extn R.L X + A.core R.bump
def middle := A.core (fun i _ => R.H i)
def requested := A.core R.goal

theorem begin_pair (hk : 0 < k) (hX : 192 ≤ X) (g : Aut K) (u : ℝ) :
    min (A.seed Z g u) (A.extn R.H X g u) = A.middle R g u ∧
    max (A.seed Z g u) (A.extn R.H X g u) = A.state R.first k 0 X g u := by
  by_cases hin : ∃ i, A.hit i g u
  · obtain ⟨i,hi⟩ := hin
    rw [seed,core_on hi,extn_on hX hi,middle,core_on hi,A.starts _ hk hX hi]
    exact ⟨min_eq_right (R.cap i),max_eq_left (R.cap i)⟩
  · push Not at hin
    simp only [seed,middle,state,Pi.add_apply,core_off hin,Nat.zero_min,Nat.zero_max,add_zero]
    exact ⟨trivial,rfl⟩

theorem end_pair (hk : 0 < k) (hX : 192 ≤ X) (g : Aut K) (u : ℝ) :
    min (A.middle R g u) (A.feed R X g u) = A.requested R g u ∧
    max (A.middle R g u) (A.feed R X g u) = A.state R.second k 0 X g u := by
  by_cases hin : ∃ i, A.hit i g u
  · obtain ⟨i,hi⟩ := hin
    rw [middle,core_on hi,feed,Pi.add_apply,Pi.add_apply,extn_on hX hi,core_on hi,
      requested,core_on hi,A.starts _ hk hX hi]
    exact R.table i g
  · push Not at hin
    simp only [middle,requested,feed,state,Pi.add_apply,core_off hin,Nat.zero_min,
      Nat.zero_max,add_zero]
    exact ⟨trivial,rfl⟩

theorem requested_on {g : Aut K} {u : ℝ} {i : Port} (hi : A.hit i g u) :
    A.requested R g u = if R.high g then R.H i else R.L i := core_on hi _

theorem requested_off {g : Aut K} {u : ℝ} (h : ∀ i, ¬ A.hit i g u) :
    A.requested R g u = 0 := core_off h _
end Station

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.begin_pair
#print axioms Station.end_pair
#print axioms Station.requested_on
#print axioms Station.requested_off
