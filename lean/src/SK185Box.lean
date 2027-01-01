import SK140Units
import SK179Match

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

/-- Algebraic integers in a common archimedean box. -/
def box185 (X : ℝ) (z : E) : Prop :=
  IsIntegral ℤ z ∧ ∀ σ : E →ₐ[ℚ] ℂ, ‖σ z‖ ≤ X

theorem zero185 {X : ℝ} (hx : 0 ≤ X) : box185 X (0 : E) :=
  ⟨isIntegral_zero,fun _ => by simpa only [map_zero,norm_zero] using hx⟩

theorem one185 {X : ℝ} (hx : 1 ≤ X) : box185 X (1 : E) :=
  ⟨isIntegral_one,fun _ => by simpa only [map_one,norm_one] using hx⟩

theorem mono185 {x : E} {X Y : ℝ} (h : box185 X x) (hx : X ≤ Y) : box185 Y x :=
  ⟨h.1,fun σ => (h.2 σ).trans hx⟩

theorem sub185 {x y : E} {X Y : ℝ} (h : box185 X x) (k : box185 Y y) :
    box185 (X+Y) (x-y) :=
  ⟨h.1.sub k.1,fun σ => by rw [map_sub]; exact
    (norm_sub_le _ _).trans (add_le_add (h.2 σ) (k.2 σ))⟩

theorem mul185 {x y : E} {X Y : ℝ} (h : box185 X x) (k : box185 Y y) :
    box185 (X*Y) (x*y) :=
  ⟨h.1.mul k.1,fun σ => by
    rw [map_mul,norm_mul]
    exact mul_le_mul (h.2 σ) (k.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (h.2 σ))⟩

theorem total185 {f : A → E} {X : ℝ} (h : ∀ i, box185 X (f i)) :
    box185 (Fintype.card A * X) (∑ i, f i) := by
  refine ⟨?_,fun σ => ?_⟩
  · exact IsIntegral.sum _ fun i _ => (h i).1
  rw [map_sum]
  exact (norm_sum_le _ _).trans (by simpa using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2 σ)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.box185
#print axioms Erdos366.Skeleton.Neutral.zero185
#print axioms Erdos366.Skeleton.Neutral.one185
#print axioms Erdos366.Skeleton.Neutral.mono185
#print axioms Erdos366.Skeleton.Neutral.sub185
#print axioms Erdos366.Skeleton.Neutral.mul185
#print axioms Erdos366.Skeleton.Neutral.total185
