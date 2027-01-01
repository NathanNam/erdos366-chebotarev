import SinkOutputs
import SinkAll
import CarryThree

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {K : Type} [Field K] [NumberField K] {M : ℕ}
namespace Station

variable (A : Station K M) (r t : ℕ) (ht : 4*764*copies r ≤ 2^t)

abbrev SlotsPlus (r t : ℕ) := (Port × Fin (2*copies r)) ⊕ Fin (2^t - 4*764*copies r)

def shuffle (r t : ℕ) (ht : 4*764*copies r ≤ 2^t) : Fin (2^t) ≃ SlotsPlus r t :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sum,tree_bound,Fintype.card_fin,Nat.add_sub_of_le ht])

def padded (ht : 4*764*copies r ≤ 2^t) (q : Port → ℕ) (i : Fin (2^t)) : Option (Pulse M) :=
  Sum.elim (A.list q (2*copies r)) (fun _ => none) (shuffle r t ht i)

include ht in
theorem padded_total (q : Port → ℕ) (hq : ∀ i, q i ≤ 2*copies r) (X : ℝ) :
    (∑ i, A.T.fill (A.padded r t ht q i) X) = A.extn q X := by
  let f (u : SlotsPlus r t) := A.T.fill (Sum.elim (A.list q (2*copies r)) (fun _ => none) u) X
  refine ((shuffle r t ht).sum_comp f).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [f,Sum.elim_inl,Sum.elim_inr,A.sum_list q _ hq]
  simp [Slots.fill]

include ht in
theorem padded_step (q : Port → ℕ) {D : Mesh} {X : ℝ} (h : A.Supports D X)
    (i : Fin (2^t)) : D.Step (A.T.fill (A.padded r t ht q i) X) := by
  unfold padded
  cases shuffle r t ht i with
  | inl u => exact A.list_step h.waves q _ u
  | inr _ => exact stepNil D

def coreBit (mask : Port → Aut K → Prop) : Bits K :=
  A.levels (fun i g => if mask i g then 1 else 0) 1 0

theorem coreBit_count (mask : Port → Aut K → Prop) (Z : ℕ) :
    Z • bit (A.coreBit mask).val =
      A.core (fun i g => if mask i g then Z else 0) := by
  funext g u
  have hb : bit (A.coreBit mask).val = A.core (fun i g => if mask i g then 1 else 0) := by
    have he := A.stack_levels (fun i g => if mask i g then 1 else 0) 1 (fun i g => by split <;> decide)
    simpa only [stack,Fin.sum_univ_one,coreBit] using he
  rw [hb,Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  by_cases he : ∃ i, A.hit i g u
  · obtain ⟨i,hi⟩ := he
    simp only [core_on hi]
    by_cases hm : mask i g <;> simp [hm]
  · push Not at he
    simp only [core_off he]
    simp

end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.padded_total
#print axioms Station.padded_step
#print axioms Station.coreBit_count
