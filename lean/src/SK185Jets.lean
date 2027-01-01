import SK185Marked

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ} {x y : E}
    (d : Presentation x y P S L n)

def active185 (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) (t : Letters (Padded d) (Coord n S)) : Prop :=
  ∃ i : ↥d.positiveMass, t = Sum.inl (Sum.inl i) ∧ a ≤ counts d.marked i.val g u

theorem jets185
    (M : Matrix (Fin N) (Letters (Padded d) (Coord n S)) (𝓞 E))
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (g : Gal(E/ℚ)) (u : ℝ) (a : ℕ) :
    jetSubspace d M R g u a = marked185 (R*M) (active185 d g u a) := by
  unfold jetSubspace marked185
  congr 1
  ext z
  constructor
  · rintro ⟨i,hi,hz⟩
    refine ⟨Sum.inl (Sum.inl i),⟨i,rfl,hi⟩,fun c => ?_⟩
    by_cases h : c = Sum.inl (Sum.inl i)
    · simpa [h,read185] using hz c
    · simpa [h,read185] using hz c
  · rintro ⟨t,⟨i,rfl,hi⟩,hz⟩
    refine ⟨i,hi,fun c => ?_⟩
    by_cases h : c = Sum.inl (Sum.inl i)
    · simpa [h,read185] using hz c
    · simpa [h,read185] using hz c

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.active185
#print axioms Erdos366.Skeleton.Neutral.jets185
