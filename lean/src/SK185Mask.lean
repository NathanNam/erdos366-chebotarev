import SK185Box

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

open Finset
variable (f : A → Fin N → E) (a : A → Prop) (b : Fin N → Prop)

def mask185 : A ⊕ Fin N → Fin N → E :=
  Sum.elim (fun i j => if a i then f i j else 0)
    (fun i j => if b i ∧ i = j then 1 else 0)

omit [Fintype A] in
theorem maskBox185 {X : ℝ} (hx : 1 ≤ X)
    (hf : ∀ i j, box185 X (f i j)) :
    ∀ i j, box185 X (mask185 f a b i j) := by
  have hh : 0 ≤ X := zero_le_one.trans hx
  rintro (i|i) j
  · simp only [mask185,Sum.elim_inl]
    split
    · exact hf i j
    · exact zero185 hh
  · simp only [mask185,Sum.elim_inr]
    split
    · exact one185 hx
    · exact zero185 hh

omit [NumberField E] [Fintype A] in
theorem masked185 (z : Fin N → E) :
    (∀ i, (∑ j, z j * mask185 f a b i j) = 0) ↔
    (∀ i, a i → (∑ j, z j * f i j) = 0) ∧ (∀ j, b j → z j = 0) := by
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [mask185,hi] using h (.inl i),
      fun j hj => by simpa [mask185,hj] using h (.inr j)⟩
  · rintro ⟨h,l⟩ (i|i)
    · by_cases hi : a i
      · simpa [mask185,hi] using h i hi
      · simp [mask185,hi]
    · by_cases hi : b i
      · simp [mask185,hi,l i hi]
      · simp [mask185,hi]

omit [NumberField E] in
theorem unitEval185 (z : Fin N → E) (i : Fin N) :
    (∑ j, z j * Erdos366.Skeleton.Depths.row E i j) = z i := by
  simp [Erdos366.Skeleton.Depths.row]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mask185
#print axioms Erdos366.Skeleton.Neutral.maskBox185
#print axioms Erdos366.Skeleton.Neutral.masked185
#print axioms Erdos366.Skeleton.Neutral.unitEval185
