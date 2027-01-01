import SK1540End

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


open Global366.GainLink.Packet
omit [IsGalois ℚ E]
set_option maxHeartbeats 580000
set_option maxRecDepth 12000

theorem silent1635 (p : Plan d G) {I : Type} [Fintype I] (i : I → Alphabet d)
    (hi : ∀ c, ∃ b, i c = Sum.inr b) (u : ℝ) (hu : 0 < u) :
    restrictTo d {p with κ₀ := u, pos := hu} i = restrictTo d p i := by
  have gone (q : Plan d G) (a : Fin q.A) (c : I) :
      windows d q a (i c) ((G:ℝ)^300) q.κ₀ q.pos (now d q (i c)) = 0 := by
    obtain ⟨b,hb⟩ := hi c
    have empty : now d q (i c) = ∅ := by rw [hb]; rfl
    rw [empty]
    simp only [windows, Finset.sum_empty]
  unfold restrictTo
  simp only [gone]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.silent1635
