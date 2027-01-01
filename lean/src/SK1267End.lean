import SK1266End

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


open Equiv Finset Real
open scoped BigOperators
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000
variable {J : Type} [Fintype J] (R : J → Type) [∀ i, Fintype (R i)] (L : Type)

abbrev pool1267 := ∀ i, (R i → L) × (Fin 1 → L)
abbrev rest1267 := (Fin (Fintype.card (Σ i, R i) - 1) → L) × (J → Fin 1 → L)

def pairs1267 : pool1267 R L ≃ ((Σ i, R i) → L) × (J → Fin 1 → L) :=
  (arrowProdEquivProdArrow J (fun i => R i → L) (fun _ => Fin 1 → L)).trans
    (prodCongr (piCurry (β:=R) (fun _ _ => L)).symm (Equiv.refl _))

def residual1267 (x : Σ i, R i) :
    {y : Σ i, R i // y ≠ x} ≃ Fin (Fintype.card (Σ i, R i) - 1) :=
  Fintype.equivFinOfCardEq (by
    simpa only [Fintype.card_subtype_eq] using
      (Fintype.card_subtype_compl (fun y => y = x)))

def extract1267 (i : J) (j : R i) : pool1267 R L ≃ rest1267 R L × L :=
  let y : Σ i, R i := ⟨i,j⟩
  let e := (piSplitAt y (fun _ => L)).trans (prodCongr (Equiv.refl L)
    (arrowCongr (residual1267 R y) (Equiv.refl L)))
  ((((pairs1267 R L).trans (prodCongr e (Equiv.refl _))).trans
      (prodAssoc _ _ _)).trans (prodComm _ _))

def split1267 (X : Type) (i : J) (j : R i) :
    X × pool1267 R L ≃ (X × rest1267 R L) × L :=
  (prodCongr (Equiv.refl X) (extract1267 R L i j)).trans (prodAssoc _ _ _).symm

theorem positions1267 (X : Type) (i : J) (j : R i) (z : X × pool1267 R L) :
    ((split1267 R L X i j z).1.1 = z.1) ∧
    ((split1267 R L X i j z).2 = (z.2 i).1 j) ∧
    ((split1267 R L X i j z).1.2.2 = fun k => (z.2 k).2) :=
  ⟨rfl,rfl,rfl⟩

variable {L} [Fintype L] [Nonempty L] {X : Type} [Fintype X]
theorem uniform1267 (i : J) (j : R i) (f : X → L → ℝ) :
    (𝔼 z : X × pool1267 R L, f z.1 ((z.2 i).1 j)) = 𝔼 x, 𝔼 l, f x l := by
  let e := split1267 R L X i j
  refine (Fintype.expect_equiv e _ (fun z => f z.1.1 z.2) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ,expect_product]
  rw [← univ_product_univ,expect_product]
  simp only [Fintype.expect_const]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pool1267
#print axioms Erdos366.Skeleton.Neutral.rest1267
#print axioms Erdos366.Skeleton.Neutral.pairs1267
#print axioms Erdos366.Skeleton.Neutral.residual1267
#print axioms Erdos366.Skeleton.Neutral.extract1267
#print axioms Erdos366.Skeleton.Neutral.split1267
#print axioms Erdos366.Skeleton.Neutral.positions1267
#print axioms Erdos366.Skeleton.Neutral.uniform1267
