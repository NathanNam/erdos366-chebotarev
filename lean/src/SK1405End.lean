import SK1404End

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


open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Sensor
variable {n : ℕ} (k : Fin (n+1))
local notation "D" => labels1392 T Q
local notation "J" => Shell901 D k.val
local notation "Y" => Missing917 D k
local notation "I₀" => interval1392 T Q

abbrev cells1405 := (J × Fin T.m) ⊕ Y
def lookup1405 := (Fintype.equivFin (cells1405 T Q k)).symm

def letter1405 (i : D) := (Q.block i.1).col i.2

def address1405 : Y ⊕ (J × D) → cells1405 T Q k
  | .inl y => .inr y
  | .inr z => .inl (z.1, letter1405 T Q z.2)

theorem inject1405 : Function.Injective (address1405 T Q k) := by
  intro z w h
  rcases z with y|⟨x,i⟩ <;> rcases w with y'|⟨x',i'⟩ <;>
    simp only [address1405,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,
      reduceCtorEq] at h ⊢
  · exact h
  · exact ⟨h.1,Q.disjoint h.2⟩

def cell1405 (c : Column911 D n) :=
  (lookup1405 T Q k).symm (address1405 T Q k ((divide917 k).symm c))

theorem injective1405 : Function.Injective (cell1405 T Q k) :=
  (lookup1405 T Q k).symm.injective.comp ((inject1405 T Q k).comp (divide917 k).symm.injective)

theorem image1405 :
    Set.range (cell1405 T Q k) = lifted1403 T Q (lookup1405 T Q k) := by
  ext u
  constructor
  · rintro ⟨c,rfl⟩
    unfold cell1405
    rw [lifted1403,Set.mem_ofPred_eq,(lookup1405 T Q k).apply_symm_apply]
    cases (divide917 k).symm c with
    | inl y => trivial
    | inr z => exact ⟨z.2,rfl⟩
  · obtain ⟨z,rfl⟩ := (lookup1405 T Q k).symm.surjective u
    rw [lifted1403,Set.mem_ofPred_eq,(lookup1405 T Q k).apply_symm_apply]
    intro h
    cases z with
    | inl z =>
      obtain ⟨i,hi⟩ : z.2 ∈ used1403 T Q := h
      refine ⟨divide917 k (.inr (z.1,i)),?_⟩
      rw [cell1405,(divide917 k).symm_apply_apply,address1405]
      exact congrArg (lookup1405 T Q k).symm (congrArg Sum.inl (Prod.ext rfl hi))
    | inr y =>
      refine ⟨divide917 k (.inl y),?_⟩
      rw [cell1405,(divide917 k).symm_apply_apply,address1405]

theorem none1405 (c : Column911 D n) :
    mode1402 T Q (lookup1405 T Q k) (cell1405 T Q k c) = none := by
  rw [cell1405,mode1402,(lookup1405 T Q k).apply_symm_apply]
  cases (divide917 k).symm c with
  | inl y => rfl
  | inr z => exact Q.unchanged z.2.1 z.2.2


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cells1405
#print axioms Erdos366.Skeleton.Neutral.lookup1405
#print axioms Erdos366.Skeleton.Neutral.letter1405
#print axioms Erdos366.Skeleton.Neutral.address1405
#print axioms Erdos366.Skeleton.Neutral.inject1405
#print axioms Erdos366.Skeleton.Neutral.cell1405
#print axioms Erdos366.Skeleton.Neutral.injective1405
#print axioms Erdos366.Skeleton.Neutral.image1405
#print axioms Erdos366.Skeleton.Neutral.none1405
