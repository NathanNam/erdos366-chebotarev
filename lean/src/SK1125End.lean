import SK1114End
import SK446End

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


open Erdos366.Chain Erdos366.Edge
variable {D F X : Type} [Field F] {N : ℕ} (τ : F →+* ℂ)
    (a : D → Fin (N+1) → X → F) (u : X)
set_option maxHeartbeats 1300000
set_option maxRecDepth 38000

def data1125 := backward1057 (fun j : Fin N => fun i => τ (a i j.castSucc u))

def last1125 := fun i => τ (a i (Fin.last N) u)

theorem small1125 {A : ℝ} (ha : ∀ i j, ‖τ (a i j u)‖ ≤ A) :
    Inputs A (data1125 τ a u) (last1125 τ a u) N := by
  refine ⟨fun i => ha i (Fin.last N),?_⟩
  intro j hj i
  rw [data1125,backward1057,dite_eq_left hj]
  exact ha i _

variable [NumberField F] [IsGalois ℚ F]

def mirror1125 (i : D) (j : Fin (N+1)) (x : X) := conjugator τ (a i j x)

theorem star1125 :
    data1125 τ (mirror1125 τ a) u = star (data1125 τ a u) := by
  funext j i
  change data1125 _ _ _ j i = star (data1125 τ a u j i)
  unfold data1125 backward1057
  split
  · simp only [mirror1125,conjugator_spec,ComplexEmbedding.conjugate_coe_eq]
    rfl
  simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.data1125
#print axioms Erdos366.Skeleton.Neutral.last1125
#print axioms Erdos366.Skeleton.Neutral.small1125
#print axioms Erdos366.Skeleton.Neutral.mirror1125
#print axioms Erdos366.Skeleton.Neutral.star1125
