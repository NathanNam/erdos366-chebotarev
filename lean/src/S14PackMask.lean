import S14AddCombined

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

/-- Either the other coefficient is coprime to the current coefficient,
or its reading is below one stable master disjoint from the current one.
The product over the coprime cases removes all those cases at once. -/
theorem masked_meet (S : Finset α) (r : α → R) (P : α → BProbe L I X)
    (ha : ∀ i ∈ S, r i ∈ ann C (P i))
    (M N U : BProbe L I X) (hm : U ≤ M) (hk : a ∈ ann C U)
    (hd : M ⊓ N = ⊥) (hn : N.Stable)
    (hc : ∀ i ∈ S, IsCoprime a (r i) ∨ P i ≤ N) :
    U ⊓ S.sup P = ⊥ := by
  classical
  let T := S.filter fun i => IsCoprime a (r i)
  let b := ∏ i ∈ T, r i
  have hcop : IsCoprime a b :=
    IsCoprime.prod_right fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨x,y,hxy⟩ := hcop
  have hy : C.star (y*b) (S.sup P) ≤ N := by
    rw [Coeff.star_finset_sup]
    refine Finset.sup_le fun i hi => ?_
    rcases hc i hi with h|h
    · have ht : i ∈ T := Finset.mem_filter.mpr ⟨hi,h⟩
      have hh : r i ∣ y*b :=
        (Finset.dvd_prod_of_mem r ht).trans (dvd_mul_left b y)
      exact (C.kill_dvd ((mem_ann C _ _).mp (ha i hi)) hh).le.trans bot_le
    · exact (C.star_mono _ h).trans (C.star_le hn _)
  have hx : C.star (x*a) (U ⊓ S.sup P) = ⊥ :=
    C.kill_down inf_le_left (C.kill_dvd ((mem_ann C _ _).mp hk) (dvd_mul_left _ _))
  have hN : U ⊓ S.sup P ≤ N := by
    have h := C.star_add (x*a) (y*b) (U ⊓ S.sup P)
    rw [hxy,Coeff.star_one,hx,bot_sup_eq] at h
    exact h.trans ((C.star_mono _ inf_le_right).trans hy)
  exact le_bot_iff.mp ((le_inf (inf_le_left.trans hm) hN).trans_eq hd)

theorem masked_sum (S : Finset α) (r : α → R) (P : α → BProbe L I X)
    (ha : ∀ i ∈ S, r i ∈ ann C (P i))
    (hs : ∀ i ∈ S, ∃ M N : BProbe L I X, P i ≤ M ∧ M ⊓ N = ⊥ ∧ N.Stable ∧
      ∀ j ∈ S, i ≠ j → IsCoprime (r i) (r j) ∨ P j ≤ N) :
    (S.sup P).cap = ∑ i ∈ S, (P i).cap := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hsub := Finset.subset_insert i S
    have h0 := Finset.mem_insert_self i S
    have hu : ∀ j ∈ S, r j ∈ ann C (P j) := fun j hj => ha j (hsub hj)
    obtain ⟨M,N,hm,hd,hn,hc⟩ := hs i h0
    have hmeet := masked_meet C S r P hu M N (P i) hm (ha i h0) hd hn
      (fun j hj => hc j (hsub hj) (by rintro rfl; contradiction))
    rw [Finset.sup_insert,Finset.sum_insert hi]
    have he := BProbe.cap_modular (P i) (S.sup P)
    rw [hmeet,BProbe.cap_bot,add_zero] at he
    rw [he]
    refine congrArg ((P i).cap + ·) (ih hu ?_)
    intro j hj
    obtain ⟨V,W,hj',hd',hw,hc'⟩ := hs j (hsub hj)
    exact ⟨V,W,hj',hd',hw,fun k hk => hc' k (hsub hk)⟩

end
end Erdos366.Sep
