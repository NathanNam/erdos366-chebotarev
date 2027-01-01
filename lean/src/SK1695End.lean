import SK1695Price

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


open Finset Erdos366.Columns OAI.NumberTheory.Beal.Profile
open scoped BigOperators NumberField
set_option maxHeartbeats 1000000
set_option maxRecDepth 12500
omit [IsGalois ℚ E]
variable {A C : Type} [Fintype C] (F : Gal(E/ℚ) → Finset A) (D : A → Band)
    (o : Gal(E/ℚ) → A → ℕ) (W : C → Band) (m : ℕ)
    (h : Gal(E/ℚ) → C → Fin m → ℝ) (a β : ℝ)

theorem debit1695 {S : Type} [Fintype S] (v w : S → ℝ) (c : ℝ)
    (hβ : 0 ≤ β) (hh : ∀ g j i, 0 ≤ h g j i)
    (ho : ∀ g, ∀ i ∈ F g, o g i ≤ m)
    (sep : ∀ i j, i ≠ j → Disjoint ((Sum.elim D W i : Band) : Set ℝ) ((Sum.elim D W j : Band) : Set ℝ))
    (bill : (∑ g, ∑ b ∈ F g, (o g b:ℝ)*(D b).len) = c) :
    (a + β - a)*c + ((∑ g, ∑ j, ∑ i, (W j).len * h g j i) + ∑ x, v x * w x) ≤
      (∑ g, area1668 (slots1695 (C:=C) F m g) (band1695 D W m) (orders1695 (C:=C) o m g)
        (fun i => heights1695 (A:=A) m h a β g i - a) m) +
          ∑ x, (a + v x - a) * w x := by
  simp only [add_sub_cancel_left,← bill,← add_assoc]
  exact add_le_add (price1695 F D o W m h a β hβ hh ho sep) le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.debit1695
