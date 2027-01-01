import SK1291End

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


open Finset Erdos366.Noise Gauss
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 64000
variable (K : Type) [Field K] [NumberField K]

def primes1292 (v₀ : FinPlace K) (V : Finset (FinPlace K)) :=
  insert v₀.resPrime (V.image FinPlace.resPrime)

theorem covers1292 (v₀ : FinPlace K) (V : Finset (FinPlace K)) :
    Nonempty ↥(primes1292 K v₀ V) ∧ ∀ v ∈ insert v₀ V, v.resPrime ∈ primes1292 K v₀ V := by
  refine ⟨⟨⟨_,mem_insert_self ..⟩⟩,?_⟩
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_image_of_mem _ hv)

local notation "Ω" => AlgebraicClosure K

structure Roots1292 (P₀ : Finset Nat.Primes) (m b : ℕ) where
  F : Type
  [field : Field F]
  [nf : NumberField F]
  [gal : IsGalois ℚ F]
  ι : K →+* F
  σ : F →+* Ω
  comp : σ.comp ι = algebraMap K Ω
  ω : F
  ho : IsPrimitiveRoot ω m
  w : P₀ → F
  hw : ∀ p : P₀, IsPrimitiveRoot (w p) (gridSize b p.val - 1)
  matchRoot : ∀ p : P₀, σ (w p) = Seed.root Ω p.val (index995 p.val b)

attribute [local instance] Roots1292.field Roots1292.nf Roots1292.gal

theorem field1292 (P : Finset Nat.Primes) (m : ℕ) [NeZero m] (b : ℕ) :
    Nonempty (Roots1292 K P m b) := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω m
  let a₀ : P → Ω := fun t => Seed.root Ω t.val (index995 t.val b)
  let S : Set Ω := insert z (Set.range a₀)
  have hs : S.Finite := (Set.finite_range a₀).insert z
  have : Finite S := hs.to_subtype
  let L := IntermediateField.adjoin K S
  have hL : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun u _ => Algebra.IsIntegral.isIntegral (R := K) u)
  let L' := L.restrictScalars ℚ
  have hL' : FiniteDimensional ℚ L' := FiniteDimensional.trans ℚ K L
  let F := IntermediateField.normalClosure ℚ L' Ω
  have fN : NumberField F := NumberField.of_module_finite ℚ F
  have fG : IsGalois ℚ F := by
    have : IsAlgClosure ℚ Ω := ⟨inferInstance,Algebra.IsAlgebraic.trans ℚ K Ω⟩
    exact IsGalois.normalClosure ℚ L' Ω
  have hle : L' ≤ F := L'.le_normalClosure
  have hinc {u : Ω} (hu : u ∈ S) : u ∈ F := hle (IntermediateField.subset_adjoin K S hu)
  let ι := (IntermediateField.inclusion hle).toRingHom.comp (algebraMap K L)
  let σ := F.val.toRingHom
  let ω : F := ⟨z,hinc (Set.mem_insert ..)⟩
  have ho : IsPrimitiveRoot ω m := IsPrimitiveRoot.of_map_of_injective (f:=σ) hz σ.injective
  let w : P → F := fun t => ⟨a₀ t,hinc (Set.mem_insert_of_mem _ (Set.mem_range_self t))⟩
  have hw (t : P) : IsPrimitiveRoot (w t) (gridSize b t.val - 1) :=
    IsPrimitiveRoot.of_map_of_injective (f:=σ) (primitive1135 P b Ω t) σ.injective
  exact ⟨{ F := F, ι := ι, σ := σ, comp := rfl, ω := ω, ho := ho, w := w, hw := hw, matchRoot := fun _ => rfl }⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.primes1292
#print axioms Erdos366.Skeleton.Neutral.covers1292
#print axioms Erdos366.Skeleton.Neutral.Roots1292
#print axioms Erdos366.Skeleton.Neutral.field1292
