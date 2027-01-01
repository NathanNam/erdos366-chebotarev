import SK1633End
import SK1637End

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


open WindowPrice
open Global366.GainLink.Packet
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1350000
set_option maxRecDepth 13400
local notation "Y₀" => Extra (Padded d)
local notation "N" => Count d
local notation "J₀" => Fin (Fintype.card (Alphabet d ⊕ Y₀))
variable {D₀ B δ : ℝ} {M : Rows d} {q : Fin (Count d) → ℕ}
    {R : Matrix (Fin (Count d)) (Fin (Count d)) (𝓞 E)} {U : Matrix (Fin (Count d)) (Extra (Padded d)) (𝓞 E)}
    {T : Matrix (Fin (Count d) ⊕ (Extra (Padded d))) (Alphabet d ⊕ (Extra (Padded d))) (𝓞 E)}
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀
local notation "D₁" => blank1593 d Y₀
local notation "j₁" => spare1595 d Y₀
local notation "e₁" => Equiv.symm (Equiv.sumAssoc (Padded d) (Tail (Padded d) (Coord n S)) Y₀)

theorem projection1640 :
    j₁ ∘ (fun b : U₀ => e₁ (Sum.inr b)) = reduced1633 d Y₀ := by
  funext i
  cases i <;> rfl

theorem context1640 (p : Plan D₁ G) :
    restrictTo D₁ p (j₁ ∘ fun b : U₀ => e₁ (Sum.inr b)) =
      restrictTo D₁ p (reduced1633 d Y₀) := by
  rw [projection1640]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.projection1640
#print axioms Erdos366.Skeleton.Neutral.context1640
