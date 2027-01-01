import SK185Mask
import SK185Kernel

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

/-- Solve the equation and support constraints with simultaneous bounds.
Zero equations encode unused constraints, keeping the exponent uniform. -/
theorem solve185 {X : ℝ} (hx : 2 ≤ X) (hN : (N:ℝ) ≤ X) (k : ℕ)
    (f : A → Fin N → E) (hf : ∀ i j, box185 (X^k) (f i j))
    (a : A → Prop) (b : Fin N → Prop) (g : Fin N → E)
    (z : Fin N → E) (ha : ∀ i, a i → (∑ j, z j * f i j) = 0)
    (hb : ∀ j, b j → z j = 0) (hg : (∑ j, z j * g j) ≠ 0) :
    ∃ y : Fin N → E, (∀ j, box185 (X^(degree185 k (Fintype.card (A ⊕ Fin N)))) (y j)) ∧
      (∀ i, a i → (∑ j, y j * f i j) = 0) ∧ (∀ j, b j → y j = 0) ∧ (∑ j, y j * g j) ≠ 0 := by
  have hp := one_le_pow₀ (show 1 ≤ X by linarith) (n := k)
  obtain ⟨y,hy,hm,hn⟩ := kernel185 hx hN k (mask185 f a b) (maskBox185 f a b hp hf) g
    ⟨z,(masked185 f a b z).mpr ⟨ha,hb⟩,hg⟩
  exact ⟨y,hy,((masked185 f a b y).mp hm).1,((masked185 f a b y).mp hm).2,hn⟩

theorem grow185 {X : ℝ} (hx : 2 ≤ X) {k l : ℕ} (hk : k ≤ l)
    {z : E} (hz : box185 (X^k) z) : box185 (X^l) z :=
  mono185 hz (pow_le_pow_right₀ (by linarith) hk)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.solve185
#print axioms Erdos366.Skeleton.Neutral.grow185
