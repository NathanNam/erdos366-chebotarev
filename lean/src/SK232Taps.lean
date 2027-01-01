import SK232Signals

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



open WindowPrice
open scoped BigOperators
variable (p : Plan d G) {C D Y I : Type} [Fintype C] [Fintype D] [Fintype Y] [Fintype I]
  (j : Y → Alphabet d) (e : C ⊕ D ≃ Y)

omit [IsGalois ℚ E] in
theorem paddedTaps232 (M : Matrix I C (𝓞 E))
    (h : I → ℝ) (k : D → ℝ) :
    let f : C → Y := fun c => e (.inl c)
    let g : D → Y := fun b => e (.inr b)
    extension (restrictTo d p j) (pad232 e M) (Sum.elim h k) =
      (extension (restrictTo d p (j ∘ f)) M h).pull (local232 d p j f) +
      (extension (restrictTo d p (j ∘ g)) (1 : Matrix D D (𝓞 E)) k).pull
        (local232 d p j g) := by
  intro f g
  unfold extension
  simp only [map_sum,Fintype.sum_sum_type,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun i _ => ?_
    rw [Test.tap,Test.tap,Test.pull_run]
    apply congrArg (fun t => Test.run (.tap t) (p.floor a + h i))
    apply Tap.ext
    · rfl
    · exact funext (leftSignal232 d p j e M a z i)
    · rfl
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun i _ => ?_
    rw [Test.tap,Test.tap,Test.pull_run]
    apply congrArg (fun t => Test.run (.tap t) (p.floor a + k i))
    apply Tap.ext
    · rfl
    · exact funext (rightSignal232 d p j e M a z i)
    · rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.paddedTaps232
