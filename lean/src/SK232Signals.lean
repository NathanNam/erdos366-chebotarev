import SK232Matrix
import SK232Take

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

variable (M : Matrix I C (𝓞 E)) (a : Fin p.A) (z : Fin (batch G))

omit [IsGalois ℚ E] [Fintype I] in
theorem leftSignal232 (i : I) (u : (restrictTo d p j).Ω) :
    let f : C → Y := fun c => e (.inl c)
    signal (restrictTo d p j) a z (pad232 e M (.inl i)) u =
      signal (restrictTo d p (j ∘ f)) a z (M i) (take232 d p j f u) := by
  intro f
  unfold signal
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [padLeft232,Sum.elim_inl,Sum.elim_inr,zero_mul,mul_zero,
    Finset.sum_const_zero,add_zero]
  rfl

omit [IsGalois ℚ E] [Fintype I] in
theorem rightSignal232 (i : D) (u : (restrictTo d p j).Ω) :
    let g : D → Y := fun b => e (.inr b)
    signal (restrictTo d p j) a z (pad232 e M (.inr i)) u =
      signal (restrictTo d p (j ∘ g)) a z ((1 : Matrix D D (𝓞 E)) i) (take232 d p j g u) := by
  intro g
  unfold signal
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [padRight232,Sum.elim_inl,Sum.elim_inr,zero_mul,mul_zero,
    Finset.sum_const_zero,zero_add]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.leftSignal232
#print axioms Erdos366.Skeleton.Neutral.rightSignal232
