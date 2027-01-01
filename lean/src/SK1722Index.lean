import SK1667End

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
set_option maxHeartbeats 650000
variable {T : Type*} [SemilatticeSup T] [OrderBot T]
variable {J : Type} [Fintype J] {K : J → Type} [∀ j, Fintype (K j)] {B : Type} [Fintype B]

theorem flat1722 (Q : J → T) (R : T) : univ.sup Q ≤ R ↔ ∀ j, Q j ≤ R := by
  exact ⟨fun h j => (Finset.le_sup (f:=Q) (mem_univ j)).trans h,
    fun h => Finset.sup_le fun j _ => h j⟩

theorem member1722 (Q : J → T) (j : J) : Q j ≤ univ.sup Q := by
  exact Finset.le_sup (f:=Q) (mem_univ j)

theorem sigma1722 (Q : ∀ j, K j → T) (R : T) :
    univ.sup (fun x : Σ j, K j => Q x.1 x.2) ≤ R ↔ ∀ j i, Q j i ≤ R := by
  rw [flat1722]
  exact ⟨fun h j i => h ⟨j,i⟩,fun h x => h x.1 x.2⟩

theorem sigmaMember1722 (Q : ∀ j, K j → T) (j : J) (i : K j) :
    Q j i ≤ univ.sup (fun x : Σ j, K j => Q x.1 x.2) := by
  exact member1722 (fun x : Σ j, K j => Q x.1 x.2) ⟨j,i⟩

theorem fibers1722 (Q : ∀ j, K j → T) :
    univ.sup (fun x : Σ j, K j => Q x.1 x.2) = univ.sup (fun j => univ.sup (Q j)) := by
  refine le_antisymm ((sigma1722 Q _).mpr ?_) ((flat1722 _ _).mpr ?_)
  · intro j i
    exact (member1722 (Q j) i).trans (member1722 (fun k => univ.sup (Q k)) j)
  · intro j
    exact (flat1722 _ _).mpr (sigmaMember1722 Q j)

theorem sum1722 (Q : J ⊕ B → T) (R : T) :
    univ.sup Q ≤ R ↔ (∀ j, Q (.inl j) ≤ R) ∧ (∀ i, Q (.inr i) ≤ R) := by
  rw [flat1722]
  exact ⟨fun h => ⟨fun j => h (.inl j),fun i => h (.inr i)⟩,
    fun h x => by cases x with
      | inl j => exact h.1 j
      | inr i => exact h.2 i⟩

theorem left1722 (Q : J ⊕ B → T) (j : J) : Q (.inl j) ≤ univ.sup Q := by
  exact member1722 Q (.inl j)

theorem right1722 (Q : J ⊕ B → T) (i : B) : Q (.inr i) ≤ univ.sup Q := by
  exact member1722 Q (.inr i)

theorem parts1722 (X : J → T) (Y : B → T) :
    univ.sup (Sum.elim X Y) = univ.sup X ⊔ univ.sup Y := by
  refine le_antisymm ((sum1722 _ _).mpr ⟨?_,?_⟩) (_root_.sup_le ?_ ?_)
  · exact fun j => (member1722 X j).trans le_sup_left
  · exact fun i => (member1722 Y i).trans le_sup_right
  · exact (flat1722 _ _).mpr (left1722 (Sum.elim X Y))
  · exact (flat1722 _ _).mpr (right1722 (Sum.elim X Y))

theorem owner1722 [DecidableEq J] (Q : ∀ j, K j → T) (j : J) :
    (univ.filter (fun x : Σ j, K j => x.1 = j)).sup (fun x => Q x.1 x.2) =
      univ.sup (Q j) := by
  refine le_antisymm (Finset.sup_le ?_) ((flat1722 _ _).mpr ?_)
  · rintro ⟨k,i⟩ h
    have he : k = j := (mem_filter.mp h).2
    subst k
    exact member1722 (Q j) i
  · intro i
    have hm : (⟨j,i⟩ : Σ j, K j) ∈ univ.filter (fun x : Σ j, K j => x.1 = j) :=
      mem_filter.mpr ⟨mem_univ _,rfl⟩
    exact Finset.le_sup (f:=fun x : Σ j, K j => Q x.1 x.2) hm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flat1722
#print axioms Erdos366.Skeleton.Neutral.member1722
#print axioms Erdos366.Skeleton.Neutral.sigma1722
#print axioms Erdos366.Skeleton.Neutral.sigmaMember1722
#print axioms Erdos366.Skeleton.Neutral.fibers1722
#print axioms Erdos366.Skeleton.Neutral.sum1722
#print axioms Erdos366.Skeleton.Neutral.left1722
#print axioms Erdos366.Skeleton.Neutral.right1722
#print axioms Erdos366.Skeleton.Neutral.parts1722
#print axioms Erdos366.Skeleton.Neutral.owner1722
