import SK147Flags
import AI21Axes
import AG21Action
import AK21Offsets

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Beal
open Erdos366.ManyBlocks Erdos366.BlockFlag Erdos366.TwoBlocks Erdos366.HeadBlock
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration OAI.NumberTheory.Transcendence.Arith
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 7500

open Global366 Global366.SlotEnergy
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

variable [IsGalois ℚ E] (b : Stage d) (m : ℕ)
local notation "dimX" => Fintype.card (Padded d)
local notation "dimY" => Fintype.card (Coord n S)
local notation "π₀" => layout dimX dimY

/-- Reindex precisely the two alphabets of the graph. -/
def axes182 : Current d ≃ Fin (dimX + dimY) :=
  (b.xOrd.sumCongr b.yOrd).trans π₀

theorem axesLeft182 (i : Padded d) :
    axes182 d b (.inl i) = left π₀ (b.xOrd i) := rfl

theorem axesRight182 (j : Coord n S) :
    axes182 d b (.inr j) = right π₀ (b.yOrd j) := rfl

def perm182 : (Current d → ModO E m) →+ (Fin (dimX + dimY) → ModO E m) where
  toFun z := z ∘ (axes182 d b).symm
  map_zero' := rfl
  map_add' := by intros; rfl

theorem permAt182 (z : Current d → ModO E m) (i : Current d) :
    perm182 d b m z (axes182 d b i) = z i :=
  congrArg z ((axes182 d b).symm_apply_apply i)

theorem permOnto182 : Function.Surjective (perm182 d b m) := by
  intro z
  exact ⟨z ∘ axes182 d b,funext fun j => congrArg z ((axes182 d b).apply_symm_apply j)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.axes182
#print axioms Erdos366.Skeleton.Neutral.axesLeft182
#print axioms Erdos366.Skeleton.Neutral.axesRight182
#print axioms Erdos366.Skeleton.Neutral.perm182
#print axioms Erdos366.Skeleton.Neutral.permAt182
#print axioms Erdos366.Skeleton.Neutral.permOnto182
