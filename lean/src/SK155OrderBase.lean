import SK155Metric
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

variable (b : Stage d) (τ : E →ₐ[ℚ] ℂ)

/-- Embedded y rows, with the flag at one specified place or with the identity basis. -/
def colRow (f : Option (Σ p : Nat.Primes, PPlace E p.val)) (i j : Coord n S) : ℂ :=
  match f with
  | none => if i = j then 1 else 0
  | some pv => τ (flag d b pv.1 pv.2 i j : E)

/-- A column satisfying all earlier y readings at this stage. -/
def colPrev (f : Option (Σ p : Nat.Primes, PPlace E p.val)) (j : Coord n S)
    (w : Coord n S → ℂ) : Prop :=
  ∀ i, b.yOrd i < b.yOrd j → (∑ l, colRow d b τ f i l * w l) = 0

end
end Erdos366.Skeleton.Neutral
