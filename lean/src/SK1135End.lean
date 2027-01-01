import SK1134End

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


open Erdos366.Noise
set_option maxHeartbeats 1600000
set_option maxRecDepth 46000
variable (P : Finset Nat.Primes) (b : ℕ)

abbrev Grid1135 := ∀ p : P, Option (Fin (gridSize b p.val - 1))

def match1135 : Grid1135 P b ≃ letters996 P b :=
  Equiv.piCongrRight fun p =>
    (finSuccEquiv (gridSize b p.val - 1)).symm.trans (finCongr (step1134 b p.val))

def word1135 {F : Type} [Field F] (w : P → F) (x : letters996 P b) : F :=
  ∏ p : P, w p ^ ((x p).val - 1)

theorem read1135 {F : Type} [Field F] (w : P → F) (τ : F →+* ℂ) (x : Grid1135 P b) :
    τ (word1135 P b w (match1135 P b x)) =
      alphabet (gridSize b ∘ Subtype.val) (τ ∘ w) x := by
  rw [word1135,map_prod,alphabet]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [map_pow]
  change τ (w p) ^ (((finSuccEquiv (gridSize b p.val - 1)).symm (x p)).val - 1) =
    gridValue (gridSize b p.val - 1) (τ (w p)) (x p)
  cases x p <;> simp [gridValue]

theorem source1135 (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    (x : letters996 P b) :
    word1135 P b (fun p => Seed.root F p.val (index995 p.val b)) x = symbol996 P b F x := rfl

theorem primitive1135 (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (p : P) :
    IsPrimitiveRoot (Seed.root F p.val (index995 p.val b)) (gridSize b p.val - 1) := by
  rw [← size1134]
  exact Seed.root_isPrimitiveRoot F _ _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Grid1135
#print axioms Erdos366.Skeleton.Neutral.match1135
#print axioms Erdos366.Skeleton.Neutral.word1135
#print axioms Erdos366.Skeleton.Neutral.read1135
#print axioms Erdos366.Skeleton.Neutral.source1135
#print axioms Erdos366.Skeleton.Neutral.primitive1135
