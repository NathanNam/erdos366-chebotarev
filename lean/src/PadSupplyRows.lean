import PadSupplyMarks
import PadSupplySize
import SinkMixed

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {K : Type} [Field K] [NumberField K] {M : ℕ}
namespace Station

variable {P : Type} {T : Slots K M} {r : ℕ}

/-- An arbitrary family of incoming scalar packets with one common tree. -/
structure Sheet (T : Slots K M) (P : Type) (r : ℕ) where
  station : P → Station K M
  same : ∀ i, (station i).T = T
  q : P → Port → ℕ
  bound : ∀ i a, q i a ≤ 2*copies r
  mask : P → Port → Aut K → Prop

namespace Sheet
variable (E : Sheet T P r)

def s (i : P) := (E.station i).coreBit (E.mask i)
def d (i : P) := (E.station i).padded r (tailDepth r) (spare r) (E.q i)

def matrix (X : ℝ) : Marks K P (Leaves r (tailDepth r)) :=
  marks (fun i => (E.s i).val) (T.bits E.d X)

def sourceOrders (X : ℝ) (i : P) : Prof K :=
  (E.station i).extn (E.q i) X +
    (E.station i).core (fun a g => if E.mask i a g then copies r else 0)

theorem row (X : ℝ) (i : P) :
    E.matrix X i = (E.station i).packet r (tailDepth r) (spare r) (E.q i) (E.mask i) X () := by
  funext l
  cases l with
  | inl _ => rfl
  | inr a =>
    change (fun g u => T.fill (E.d i a) X g u = 1) =
      (fun g u => (E.station i).T.fill (E.d i a) X g u = 1)
    rw [E.same]

theorem count (X : ℝ) : counts (E.matrix X) = E.sourceOrders X := by
  funext i
  refine Eq.trans ?_ ((E.station i).packet_count r (tailDepth r) (spare r) _ (E.bound i) (E.mask i) X)
  unfold counts indicator
  rw [E.row]

theorem step {X : ℝ} {D : Mesh} (hs : ∀ i, (E.station i).Supports D X)
    (i : P) (l : Leaves r (tailDepth r)) : D.Step (indicator (E.matrix X) i l) := by
  have he := (E.station i).packet_step r (tailDepth r) (spare r) (E.q i) (E.mask i) (hs i) l
  unfold indicator at he ⊢
  rw [E.row]
  exact he

theorem peak (X : ℝ) (i : P) (g : Aut K) (u : ℝ) :
    E.sourceOrders X i g u ≤ 3057 * copies r := by
  have hv := (E.station i).extn_le (E.q i) (E.bound i) X g u
  unfold sourceOrders
  simp only [Pi.add_apply]
  by_cases he : ∃ a, (E.station i).hit a g u
  · obtain ⟨a,ha⟩ := he
    rw [core_on ha]
    split <;> omega
  · push Not at he
    rw [core_off he]
    omega

end Sheet

end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.Sheet.row
#print axioms Station.Sheet.count
#print axioms Station.Sheet.step
#print axioms Station.Sheet.peak
