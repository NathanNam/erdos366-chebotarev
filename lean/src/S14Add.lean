import A64Ann
import Mathlib.RingTheory.Coprime.Lemmas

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

/-- The meet of readings with comaximal annihilators is the floor. -/
theorem meet_floor (ha : a ∈ ann C P) (hb : b ∈ ann C Q) (hc : IsCoprime a b) :
    P ⊓ Q = ⊥ := by
  obtain ⟨r,s,h⟩ := hc
  have ha' : a ∈ ann C (P ⊓ Q) := reverse_ann C inf_le_left ha
  have hb' : b ∈ ann C (P ⊓ Q) := reverse_ann C inf_le_right hb
  have h1 : (1 : R) ∈ ann C (P ⊓ Q) := by
    rw [← h]
    exact (ann C _).add_mem ((ann C _).mul_mem_left r ha') ((ann C _).mul_mem_left s hb')
  simpa only [mem_ann,Coeff.star_one] using h1

theorem separated_pair (ha : a ∈ ann C P) (hb : b ∈ ann C Q) (hc : IsCoprime a b) :
    (P ⊔ Q).cap = P.cap + Q.cap := by
  rw [← BProbe.cap_modular,meet_floor C ha hb hc,BProbe.cap_bot,add_zero]

theorem product_ann (S : Finset α) (r : α → R) (P : α → BProbe L I X)
    (ha : ∀ i ∈ S, r i ∈ ann C (P i)) :
    (∏ i ∈ S, r i) ∈ ann C (S.sup P) := by
  rw [mem_ann,Coeff.star_finset_sup]
  refine le_bot_iff.mp (Finset.sup_le fun i hi => ?_)
  exact (C.kill_dvd ((mem_ann C _ _).mp (ha i hi)) (Finset.dvd_prod_of_mem r hi)).le

theorem separated_family (S : Finset α) (r : α → R) (P : α → BProbe L I X)
    (ha : ∀ i ∈ S, r i ∈ ann C (P i))
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (r i) (r j)) :
    (S.sup P).cap = ∑ i ∈ S, (P i).cap := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hsub := Finset.subset_insert i S
    have h0 := Finset.mem_insert_self i S
    have hs : ∀ j ∈ S, r j ∈ ann C (P j) := fun j hj => ha j (hsub hj)
    have hsep : IsCoprime (r i) (∏ j ∈ S, r j) :=
      IsCoprime.prod_right fun j hj => hc i h0 j (hsub hj) (by rintro rfl; contradiction)
    rw [Finset.sup_insert,Finset.sum_insert hi,
      separated_pair C (ha i h0) (product_ann C S r P hs) hsep,
      ih hs (fun j hj k hk => hc j (hsub hj) k (hsub hk))]

/-- Orders and masters can vary even within a slot. The split is only
between slots, where the generators are assumed pairwise coprime. -/
theorem separated_sup (S : Finset α) (ξ : α → R) (T : α → Finset β)
    (o : α → β → ℕ) (P : α → β → BProbe L I X)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (ξ i) (ξ j)) :
    (S.sup fun i => (T i).sup fun a => C.ker (ξ i ^ o i a) (P i a)).cap =
      ∑ i ∈ S, ((T i).sup fun a => C.ker (ξ i ^ o i a) (P i a)).cap := by
  refine separated_family C S (fun i => ∏ a ∈ T i, ξ i ^ o i a) _ ?_ ?_
  · intro i _
    exact product_ann C (T i) (fun a => ξ i ^ o i a) _ (fun _ _ => C.kill_ker _ _)
  · intro i hi j hj hne
    exact IsCoprime.prod_left fun _ _ => IsCoprime.prod_right fun _ _ => (hc i hi j hj hne).pow

end
end Erdos366.Sep
