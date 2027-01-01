import SK185Box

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

/-- Height exponent after eliminating a fixed number of homogeneous equations. -/
def degree185 (k : ℕ) : ℕ → ℕ
  | 0 => k
  | l+1 => 3 * degree185 k l + 2

theorem degreeBase185 (k l : ℕ) : k ≤ degree185 k l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [degree185]
    omega

theorem kernelDot185 {X : ℝ} (hx : 2 ≤ X) (hN : (N:ℝ) ≤ X) (k : ℕ)
    {a f : Fin N → E} (ha : ∀ j, box185 (X^k) (a j))
    (hf : ∀ j, box185 (X^k) (f j)) :
    box185 (X^(2*k+1)) (∑ j, a j * f j) := by
  have hx' : 0 ≤ X := by linarith
  refine mono185 (total185 fun j => mul185 (ha j) (hf j)) ?_
  rw [Fintype.card_fin, pow_succ, two_mul, pow_add, mul_comm _ X]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

/-- A pairwise cancellation keeps all coefficients integral.
Two dot products, a multiplication and a subtraction give the exponent. -/
theorem kernelCross185 {X : ℝ} (hx : 2 ≤ X) (hN : (N:ℝ) ≤ X) (k : ℕ)
    {a b f : Fin N → E} (ha : ∀ j, box185 (X^k) (a j))
    (hb : ∀ j, box185 (X^k) (b j)) (hf : ∀ j, box185 (X^k) (f j))
    (j : Fin N) :
    box185 (X^(3*k+2)) ((∑ t, a t * f t) * b j - (∑ t, b t * f t) * a j) := by
  have hx' : 0 ≤ X := by linarith
  refine mono185 (sub185 (mul185 (kernelDot185 hx hN k ha hf) (hb j))
    (mul185 (kernelDot185 hx hN k hb hf) (ha j))) ?_
  rw [← pow_add, ← two_mul, show 3*k+2 = (2*k+1+k)+1 by omega, pow_succ, mul_comm _ X]
  exact mul_le_mul_of_nonneg_right hx (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.degree185
#print axioms Erdos366.Skeleton.Neutral.degreeBase185
#print axioms Erdos366.Skeleton.Neutral.kernelDot185
#print axioms Erdos366.Skeleton.Neutral.kernelCross185
