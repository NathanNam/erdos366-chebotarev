import R59Swap

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane} {k : ℕ} {h : D → Fin (k+1)}
variable {X Y : Type}
variable [Fintype D] [Fintype X] {S : D → X → K}

/-- The two costs are bounded before choosing the rear scale, the product
decomposition of the assignment, the extra sites or the chosen type. -/
def Compares (P : PlanePrice v) (L : Layout Plane X) (S : D → X → K)
    (b : Plane) (C : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] {Z : I → Type} [∀ i, Fintype (Z i)]
    (a : Plane) (g : D → ∀ i, Z i) (B : I → Finset Plane),
    whole P a (Layout.atom b D) g B (unitBody D K) ≤ whole P a L g B S + C ∧
    ∀ {k : ℕ} {h : D → Fin (k+1)}, 0 < k → (wordsOf h).Nonempty →
      restricted P a L g B S h ≤ restricted P a (Layout.atom b D) g B (unitBody D K) h + C

theorem uniform [Nonempty D] (P : PlanePrice v) (L : Layout Plane X)
    (hs : separated S) (b : Plane) : ∃ C, 0 ≤ C ∧ Compares P L S b C := by
  let N := Layout.atom b D
  have hu := unit_separated D K
  obtain ⟨M,u,_,hm⟩ := selector P L N hs hu
  obtain ⟨M',u',_,hm'⟩ := selector P N L hu hs
  let c := P.real (L.prod N) M
  let c' := P.real (N.prod L) M'
  refine ⟨max 0 (max c c'),le_max_left _ _,?_⟩
  intro I _ Z _ a g B
  constructor
  · have ht := (convert_one P a L N g B hm).trans
      (add_le_add (P.val_le_real _ _) (P.val_le_real _ _))
    rw [P.val_eq_real _ (attached_ne g B hu),← WithBot.coe_add,WithBot.coe_le_coe] at ht
    exact ht.trans (add_le_add le_rfl ((le_max_left c c').trans (le_max_right _ _)))
  intro k h hk hh
  exact (per_copy P a N L g B hm' hs hk hh).trans
    (add_le_add le_rfl ((le_max_right c c').trans (le_max_right _ _)))

end
end Erdos366.Rear
