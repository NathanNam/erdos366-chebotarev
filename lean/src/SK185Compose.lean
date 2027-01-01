import SK185KernelBounds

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

open Finset
omit [Fintype A] [NumberField E] in
theorem composed185 (v : Module.Basis (Fin N) E (Fin N → E)) (W : Fin N → A → E)
    (hw : LinearIndependent E W) :
    LinearIndependent E (fun i a => ∑ j, v i j * W j a) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c he
  have h (j : Fin N) : (∑ i, c i * v i j) = 0 := by
    refine Fintype.linearIndependent_iff.mp hw (fun t => ∑ i, c i * v i t) ?_ j
    ext a
    have hh := congrFun he a
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Finset.mul_sum] at hh
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Finset.sum_mul,mul_assoc]
    rw [sum_comm]
    exact hh
  apply Fintype.linearIndependent_iff.mp v.linearIndependent c
  ext j
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h j

omit [Fintype A] in
theorem fromEntries185 {W : Matrix (Fin N) A (𝓞 E)} {X : ℝ}
    (hw : boundedEntries W X) (j : Fin N) (a : A) : box185 X (W j a : E) :=
  ⟨(W j a).property,hw j a⟩

omit [Fintype A] in
theorem product185 (M : Matrix (Fin N) A (𝓞 E)) (R : Matrix (Fin N) (Fin N) (𝓞 E))
    {X : ℝ} (hx : 2 ≤ X) (hN : (N:ℝ) ≤ X)
    (hM : boundedEntries M X) (hR : boundedEntries R X) :
    ∀ j a, box185 (X^3) ((R*M) j a : E) := by
  intro j a
  have h₁ (i : Fin N) : box185 (X^1) (R j i : E) := by
    rw [pow_one]; exact fromEntries185 hR j i
  have h₂ (i : Fin N) : box185 (X^1) (M i a : E) := by
    rw [pow_one]; exact fromEntries185 hM i a
  simpa only [Matrix.mul_apply,map_sum,map_mul]
    using kernelDot185 hx hN 1 h₁ h₂

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.composed185
#print axioms Erdos366.Skeleton.Neutral.fromEntries185
#print axioms Erdos366.Skeleton.Neutral.product185
