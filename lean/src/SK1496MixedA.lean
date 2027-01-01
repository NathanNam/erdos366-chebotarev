import SK242End
import SK1493End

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


open Global366.GainLink.Packet
open scoped BigOperators

variable (r : TestIndex d ⊕ Current d ≃ Fin (Count d))
  (M : Matrix (TestIndex d) (Current d) (𝓞 E))

def joinMix1496 : Current d ⊕ Current d ≃ Alphabet d :=
  Equiv.sumAssoc (Padded d) (Coord n S) (Current d)

def blockMix1496 : Matrix (TestIndex d ⊕ Current d) (Alphabet d) (𝓞 E) :=
  (Matrix.fromBlocks M M 0 (1 : Matrix (Current d) (Current d) (𝓞 E))).submatrix
    id (joinMix1496 d).symm

def allMix1496 : Calibration.Rows d := (blockMix1496 d M).submatrix r.symm id

omit [IsGalois ℚ E] in
theorem leftMix1496 (i : TestIndex d) :
    allMix1496 d r M (r (.inl i)) = mixedRows d M i := by
  funext c
  rcases c with k | (b|z) <;> simp [allMix1496,blockMix1496,joinMix1496,mixedRows]

omit [IsGalois ℚ E] in
theorem rightMix1496 (b : Current d) :
    allMix1496 d r M (r (.inr b)) =
      (fun c => if (.inr (.inr b) : Alphabet d) = c then 1 else 0) := by
  funext c
  rcases c with k | (j|z) <;> simp [allMix1496,blockMix1496,joinMix1496,Matrix.one_apply]

omit [IsGalois ℚ E] in
theorem actMix1496 (v : Alphabet d → 𝓞 E) :
    (blockMix1496 d M).mulVec v =
      Sum.elim (M.mulVec (fun i => v (joinMix1496 d (.inl i)) + v (.inr (.inr i))))
        (fun i => v (.inr (.inr i))) := by
  have he : (blockMix1496 d M).mulVec v =
      (Matrix.fromBlocks M M 0 (1 : Matrix (Current d) (Current d) (𝓞 E))).mulVec
        (v ∘ joinMix1496 d) := by
    funext i
    unfold Matrix.mulVec dotProduct
    rw [← (joinMix1496 d).sum_comp (fun c => blockMix1496 d M i c * v c)]
    simp [blockMix1496]
  simp only [he, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
    zero_add, ← Matrix.mulVec_add]
  rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joinMix1496
#print axioms Erdos366.Skeleton.Neutral.blockMix1496
#print axioms Erdos366.Skeleton.Neutral.allMix1496
#print axioms Erdos366.Skeleton.Neutral.leftMix1496
#print axioms Erdos366.Skeleton.Neutral.rightMix1496
#print axioms Erdos366.Skeleton.Neutral.actMix1496
