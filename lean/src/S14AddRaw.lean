import S14AddStack

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone
open Erdos366.Action
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {P Q : BProbe L I X} {a b : R} {α β : Type*}

variable {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

/-- At an arbitrary common floor, the cap of the restricted join
is the sum of the unrestricted slot caps. -/
theorem split_raw (a : Plane) (S : Finset α) (ξ : α → R) (T : α → Finset β)
    (o : α → β → ℕ) (P : α → β → BProbe L I X) (F : α → β → Probe L I X)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (ξ i) (ξ j))
    (f : ∀ i, Y i →+ X i) (M : BProbe L I X)
    (hm : ∀ i ∈ S, ∀ j ∈ T i, P i j ≤ M ∧ F i j = (P i j).raw)
    (hk : (M.pull f).cap = M.cap) :
    (stack a S fun i => stack a (T i) fun j =>
      (((F i j).shift a).transfer (C.act (ξ i ^ o i j)) (Probe.tap a)).pull a f).cap a =
    ∑ i ∈ S, (stack a (T i) fun j =>
      ((F i j).shift a).transfer (C.act (ξ i ^ o i j)) (Probe.tap a)).cap a := by
  let G := fun i j => C.ker (ξ i ^ o i j) (P i j)
  have eq (i : α) (hi : i ∈ S) (j : β) (hj : j ∈ T i) :
      ((F i j).shift a).transfer (C.act (ξ i ^ o i j)) (Probe.tap a) =
      (G i j).raw.shift a := by
    rw [(hm i hi j hj).2,← shift_ker]
  have hp : (stack a S fun i => stack a (T i) fun j =>
      (((F i j).shift a).transfer (C.act (ξ i ^ o i j)) (Probe.tap a)).pull a f) =
      ((S.sup fun i => (T i).sup fun j => (G i j).pull f).raw.shift a) := by
    rw [← stack_shift]
    apply stack_congr
    intro i hi
    rw [← stack_shift]
    apply stack_congr
    intro j hj
    rw [eq i hi j hj,pull_shift_zero,BProbe.raw_pull]
  rw [hp,Probe.cap,Probe.len_shift,add_sub_cancel_right,← BProbe.scale_cap]
  have h := separated_pull C S ξ T o P hc f M (fun i hi j hj => (hm i hi j hj).1) hk
  unfold G
  rw [h,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← stack_size a (T i) (G i)]
  exact congrArg (fun p => Probe.cap p a)
    (stack_congr a (T i) fun j hj => (eq i hi j hj).symm)

end
end Erdos366.Sep
