import SK387Node
import SK387Tail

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

theorem paired387 (B C : Band) (w v : ℝ) (α : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ y : Fin N → ℝ, (∀ i, 0 < y i) →
      let D := fun i : Fin (N+1) => w * Sensor.ratio B ^ i.val
      let E := fun i : Fin (N+1) => v * Sensor.ratio C ^ i.val
      sideTotal387 D y α + sideTotal387 E y α +
        (∑ i : Fin N, extra387 (D i.castSucc) (E i.castSucc) (D i.succ) (E i.succ) (y i)) <
      (∑ i : Fin N, target259 (D i.succ) (E i.succ)
        (D i.castSucc-D i.succ) (E i.castSucc-E i.succ) (y i)) +
        (w+v)*Real.exp (-2*α)/2 + ε := by
  filter_upwards [small387 B C w v he] with N hN
  intro y hy D E
  have h₀ : D 0 = w := by simp [D]
  have h₁ : E 0 = v := by simp [E]
  have h₂ : terminal259 (D (Fin.last N)) (E (Fin.last N)) < ε :=
    lt_of_le_of_lt (le_abs_self _) hN
  rw [joint387 D E y hy α,h₀,h₁,add_right_comm]
  exact add_lt_add_right h₂ _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.paired387
