import S14AddLayers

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

/-- The single-slot layer recurrence at a common floor. Capacity
of the first-order kernel is supplied on every subfamily, and the
uniform scalar representation lets its pull distribute over joins. -/
theorem tower_cap (r η : R) (S : Finset α) (P : α → BProbe L I X)
    (A : Finset α → ℝ) (hst : ∀ i ∈ S, (P i).Stable)
    (hf : ∀ U ⊆ S, C.ker r (U.sup P) = C.star η (U.sup P))
    (J : ℕ) (h : ∀ U ⊆ S, ∀ j ≤ J, (C.ker (r^j) (U.sup P)).cap = j * A U)
    (o : α → ℕ) (ho : ∀ i ∈ S, o i ≤ J) :
    (S.sup fun i => C.ker (r ^ o i) (P i)).cap =
      ∑ k ∈ Finset.range J, A (S.filter fun i => k < o i) := by
  induction J generalizing o with
  | zero =>
    have h0 : (S.sup fun i => C.ker (r ^ o i) (P i)) = ⊥ := by
      refine le_bot_iff.mp (Finset.sup_le fun i hi => ?_)
      rw [Nat.eq_zero_of_le_zero (ho i hi),order_zero]
    simp [h0]
  | succ J ih =>
    have hu := h (S.filter fun i => 0 < o i) (Finset.filter_subset _ _) 1 (by omega)
    rw [pow_one,Nat.cast_one,one_mul] at hu
    have hev :
        C.star r (S.sup fun i => C.ker (r ^ o i) (P i)) =
          S.sup fun i => C.ker (r ^ (o i - 1)) (P i) := by
      rw [Coeff.star_finset_sup]
      apply Finset.sup_congr rfl
      intro i hi
      refine pull_down C r (P i) (hst i hi) (o i) (A {i}) ?_
      intro j hj
      simpa only [Finset.sup_singleton] using
        h {i} (Finset.singleton_subset_iff.mpr hi) j (hj.trans (ho i hi))
    rw [← C.cap_add r,first_killed C r η S o P hf,hu,hev,Finset.sum_range_succ']
    rw [ih (fun U hu j hj => h U hu j (by omega)) (fun i => o i - 1)
      (fun i hi => Nat.sub_le_iff_le_add.mpr (ho i hi))]
    congr 1
    refine Finset.sum_congr rfl fun k _ => congrArg A ?_
    exact Finset.filter_congr fun i _ => by omega

end
end Erdos366.Sep
