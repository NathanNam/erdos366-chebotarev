import SK361End
import SK360End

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Finset Interlace Station Submodule
open Census.Pivot Grade
variable {K I J : Type} [Field K] {k v : ℕ}
variable [Fintype I] [Fintype J]
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

def flex371 (k : ℕ) (ρ : Option (Lowering I J) → ℕ) :=
  Guide.code (Grade.height (k:=k) ρ)

variable (ρ : Option (Lowering I J) → ℕ)

theorem injective371 (k : ℕ) : Function.Injective (flex371 k ρ) := Guide.code_inj _

theorem root371 (a b : Option (Remaining I J k))
    (h : flex371 k ρ a ≤ flex371 k ρ b) : ρ (root a) ≤ ρ (root b) := by
  have bounds (z : Option (Remaining I J k)) :
      ρ (root z) * (2*k+1) ≤ Grade.height ρ z ∧
      Grade.height ρ z < (ρ (root z)+1) * (2*k+1) := by
    rw [Nat.add_mul,one_mul]
    rcases z with _|⟨j,l⟩
    · simp [root,Grade.height]
    · simp [root,Grade.height, Nat.lt_succ_of_le (pos_bound l)]
  have he := ((bounds a).1.trans (Guide.code_le h)).trans_lt (bounds b).2
  by_contra! hh
  exact he.not_ge (Nat.mul_le_mul_right (2*k+1) hh)

theorem position371 (j : Lowering I J) (a b : Line k)
    (h : flex371 k ρ (some (j,a)) ≤ flex371 k ρ (some (j,b))) : pos a ≤ pos b := by
  have he := Guide.code_le h
  simpa [Grade.height] using he


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.flex371
#print axioms Erdos366.Skeleton.Neutral.injective371
#print axioms Erdos366.Skeleton.Neutral.root371
#print axioms Erdos366.Skeleton.Neutral.position371
