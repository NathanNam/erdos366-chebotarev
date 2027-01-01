import SK871End
import SK869End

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


open Finset Erdos366.Register
set_option maxHeartbeats 5400000
set_option maxRecDepth 29000
variable {K D B : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Fintype D]
    (g : D → Gal(K/ℚ)) (φ : K →+* ℂ)

def key872 (i : D) := rep870 (partner φ) (g i)
def sign872 (i : D) := key872 g φ i ≠ g i
abbrev occupied872 := Set.range (key872 g φ)
def index872 (i : B × D) : B × occupied872 g φ :=
  (i.1,⟨key872 g φ i.2,⟨i.2,rfl⟩⟩)

omit [Fintype D] in
theorem onto872 : Function.Surjective (index872 (B:=B) g φ) := by
  rintro ⟨b,_,i,rfl⟩
  exact ⟨(b,i),rfl⟩

omit [Fintype D] in
theorem keyEq872 (i j : B × D) :
    index872 g φ i = index872 g φ j ↔ i.1 = j.1 ∧ key872 g φ i.2 = key872 g φ j.2 := by
  simp only [index872,Prod.mk.injEq,Subtype.ext_iff]

omit [Fintype D] in
theorem same872 {i j : B × D} (e : index872 g φ i = index872 g φ j)
    (h : sign872 g φ i.2 ↔ sign872 g φ j.2) : i.1 = j.1 ∧ g i.2 = g j.2 :=
  ⟨((keyEq872 g φ i j).mp e).1,same870 _ (partner_involutive φ)
    ((keyEq872 g φ i j).mp e).2 h⟩

theorem size872 [Fintype B] (c : B × occupied872 g φ) :
    Fintype.card {j : B × D // index872 g φ j = c} ≤ Fintype.card D := by
  refine Fintype.card_le_of_injective (fun j => j.val.2) ?_
  intro i j h
  exact Subtype.ext (Prod.ext ((keyEq872 g φ i.val j.val).mp
    (i.property.trans j.property.symm)).1 h)

omit [Fintype D] in
theorem actual872 (z : B → K) (i : B × D) :
    φ (g i.2 (z i.1)) = if sign872 g φ i.2 then
      star (φ ((index872 g φ i).2.val (z (index872 g φ i).1))) else
      φ ((index872 g φ i).2.val (z (index872 g φ i).1)) :=
  by
    have e := signal870 φ (g i.2) (z i.1)
    by_cases h : sign872 g φ i.2
    · rw [ite_eq_left h]
      unfold sign872 key872 at h
      rw [ite_eq_left h] at e
      exact e
    rw [ite_eq_right h]
    unfold sign872 key872 at h
    rw [ite_eq_right h] at e
    exact e

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.key872
#print axioms Erdos366.Skeleton.Neutral.sign872
#print axioms Erdos366.Skeleton.Neutral.occupied872
#print axioms Erdos366.Skeleton.Neutral.index872
#print axioms Erdos366.Skeleton.Neutral.onto872
#print axioms Erdos366.Skeleton.Neutral.keyEq872
#print axioms Erdos366.Skeleton.Neutral.same872
#print axioms Erdos366.Skeleton.Neutral.size872
#print axioms Erdos366.Skeleton.Neutral.actual872
