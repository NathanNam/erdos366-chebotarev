import S14Add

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

/-- If pulling the common master preserves its capacity, the full
pulled join has the sum of the original component capacities. -/
theorem separated_pull (S : Finset α) (ξ : α → R) (T : α → Finset β)
    (o : α → β → ℕ) (P : α → β → BProbe L I X)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (ξ i) (ξ j))
    (f : ∀ i, Y i →+ X i) (M : BProbe L I X)
    (hm : ∀ i ∈ S, ∀ a ∈ T i, P i a ≤ M)
    (hk : (M.pull f).cap = M.cap) :
    (S.sup fun i => (T i).sup fun a => (C.ker (ξ i ^ o i a) (P i a)).pull f).cap =
      ∑ i ∈ S, ((T i).sup fun a => C.ker (ξ i ^ o i a) (P i a)).cap := by
  have h : (S.sup fun i => (T i).sup fun a => C.ker (ξ i ^ o i a) (P i a)) ≤ M :=
    Finset.sup_le fun i hi => Finset.sup_le fun a ha =>
      (C.ker_le _ _).trans (hm i hi a ha)
  have he := BProbe.cap_pull_sub f h hk
  simp only [BProbe.pull_finset_sup] at he
  exact he.trans (separated_sup C S ξ T o P hc)

end
end Erdos366.Sep
