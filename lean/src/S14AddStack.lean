import S14AddPull
import R68Observation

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

/-- Join at a specified floor. An empty family contributes just the floor. -/
def stack (a : Plane) (S : Finset α) (p : α → Probe L I Y) : Probe L I Y :=
  if h : S.Nonempty then S.sup' h p else Probe.tap a

theorem stack_congr (a : Plane) (S : Finset α) {p q : α → Probe L I Y}
    (h : ∀ i ∈ S, p i = q i) : stack a S p = stack a S q := by
  unfold stack
  split
  · apply Finset.sup'_congr _ rfl h
  · rfl

theorem stack_shift (a : Plane) (S : Finset α) (p : α → BProbe L I Y) :
    stack a S (fun i => (p i).raw.shift a) = (S.sup p).raw.shift a := by
  by_cases h : S.Nonempty
  · rw [stack,dite_eq_left h,BProbe.raw_finset_sup h]
    exact (map_finset_sup' (⟨(·.shift a),fun A B => Probe.shift_sup A B a⟩ :
      SupHom (Probe L I Y) (Probe L I Y)) h (fun i => (p i).raw)).symm
  · rw [stack,dite_eq_right h,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sup_empty,
      BProbe.raw_bot,Probe.shift_tap,zero_add]

theorem stack_size (a : Plane) (S : Finset α) (p : α → BProbe L I Y) :
    (stack a S fun i => (p i).raw.shift a).cap a = BProbe.scale u I (S.sup p).cap := by
  rw [stack_shift,Probe.cap,Probe.len_shift,add_sub_cancel_right,BProbe.scale_cap]

end
end Erdos366.Sep
