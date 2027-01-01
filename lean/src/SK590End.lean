import SK589End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open WindowPrice Finset
open scoped BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 21000
variable (p : Plan d G)
  (s : Gal(E/ℚ) → Prop) (z : Gal(E/ℚ) → L × Gal(E/ℚ) × Band)
  (h : ∀ (φ : E →+* ℂ) g, s (partner φ g) ↔ ¬ s g)
  (hz : ∀ g, (z g).2.1 = g)


variable {q t m n : ℝ}
  (h₀ : ∀ g, s g → reciprocal d p (z g) = (q,q+m))
  (h₁ : ∀ g, ¬s g → reciprocal d p (z g) = (t,t+n))

include h hz h₀ h₁

theorem raw590 (φ : E →+* ℂ) :
    rawAt d p (univ.image z) φ =
      (Fintype.card Gal(E/ℚ) : ℝ)/2 *
      ((rawOne (q,q+m) + rawOne (t,t+n))/2 - rawBetween (q,q+m) (-(t+n),-t)/2) := by
  have hA := split589 s h φ (fun g => rawOne (reciprocal d p (z g)))
    (rawOne (q,q+m)) (rawOne (t,t+n)) (fun g hg => congrArg _ (h₀ g hg))
      (fun g hg => congrArg _ (h₁ g hg))
  have hB (g) :
      rawBetween (reciprocal d p (z g))
        (-(reciprocal d p (z (partner φ g))).2,-(reciprocal d p (z (partner φ g))).1) =
        rawBetween (q,q+m) (-(t+n),-t) := by
    by_cases hg : s g
    · rw [h₀ _ hg,h₁ _ (fun a => (h φ g).mp a hg)]
    · rw [h₁ _ hg,h₀ _ ((h φ g).mpr hg)]
      exact crossSwap244 q (q+m) t (t+n)
  unfold rawAt
  rw [image589 z hz,image589 z hz,hA]
  simp_rw [cross589 d p s z h hz φ,hB]
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem width590 (φ : E →+* ℂ) :
    (∑ a ∈ univ.image z, ((reciprocal d p a).2 - (reciprocal d p a).1)) =
      (Fintype.card Gal(E/ℚ) : ℝ)/2 * (m+n) := by
  rw [image589 z hz]
  refine split589 s h φ _ m n ?_ ?_
  · intro g hg
    rw [h₀ _ hg]
    exact add_sub_cancel_left _ _
  · intro g hg
    rw [h₁ _ hg]
    exact add_sub_cancel_left _ _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.raw590
#print axioms Erdos366.Skeleton.Neutral.width590
