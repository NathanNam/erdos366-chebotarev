import SK859End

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


open Finset
set_option maxHeartbeats 4100000
set_option maxRecDepth 27000
variable {G : Type} (τ : G → G)

def rep870 (g : G) : G :=
  let _ := linearOrderOfSTO (WellOrderingRel (α:=G))
  min g (τ g)

theorem either870 (g : G) : rep870 τ g = g ∨ rep870 τ g = τ g := by
  let _ := linearOrderOfSTO (WellOrderingRel (α:=G))
  exact min_choice g (τ g)

variable (ht : Function.Involutive τ)
include ht

theorem invariant870 (g : G) : rep870 τ (τ g) = rep870 τ g := by
  let _ := linearOrderOfSTO (WellOrderingRel (α:=G))
  change min (τ g) (τ (τ g)) = min g (τ g)
  rw [ht g,min_comm]

theorem classify870 (g h : G) :
    rep870 τ g = rep870 τ h ↔ g = h ∨ g = τ h := by
  constructor
  · intro he
    rcases either870 τ g with hg|hg <;> rcases either870 τ h with hh|hh <;>
      rw [hg,hh] at he
    · exact Or.inl he
    · exact Or.inr he
    · exact Or.inr ((ht g).symm.trans (congrArg τ he))
    exact Or.inl (ht.injective he)
  rintro (rfl|rfl)
  · rfl
  exact invariant870 τ ht _

theorem same870 {g h : G} (he : rep870 τ g = rep870 τ h)
    (hs : rep870 τ g ≠ g ↔ rep870 τ h ≠ h) : g = h := by
  by_cases hg : rep870 τ g = g
  · exact hg.symm.trans (he.trans (not_not.mp (fun hn => (hs.mpr hn) hg)))
  exact ht.injective (((either870 τ g).resolve_left hg).symm.trans
    (he.trans ((either870 τ h).resolve_left (hs.mp hg))))

omit ht in
theorem signal870 (φ : E →+* ℂ) (g : Gal(E/ℚ)) (z : E) :
    φ (g z) = if rep870 (partner φ) g ≠ g then
        star (φ (rep870 (partner φ) g z)) else φ (rep870 (partner φ) g z) := by
  split
  next h =>
    rw [(either870 (partner φ) g).resolve_left h,partner_spec,
      ComplexEmbedding.conjugate_coe_eq]
    exact (star_star (φ (g z))).symm
  next h => rw [not_not.mp h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rep870
#print axioms Erdos366.Skeleton.Neutral.either870
#print axioms Erdos366.Skeleton.Neutral.invariant870
#print axioms Erdos366.Skeleton.Neutral.classify870
#print axioms Erdos366.Skeleton.Neutral.same870
#print axioms Erdos366.Skeleton.Neutral.signal870
