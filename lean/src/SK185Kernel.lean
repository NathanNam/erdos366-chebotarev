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

omit [NumberField E] in
theorem kernelLeft185 (u v : E) (a b f : Fin N → E) :
    (∑ j, (u * b j - v * a j) * f j) =
      u * (∑ j, b j * f j) - v * (∑ j, a j * f j) := by
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

omit [NumberField E] in
theorem kernelRight185 (u v : E) (f g b : Fin N → E) :
    (∑ j, b j * (u * g j - v * f j)) =
      u * (∑ j, b j * g j) - v * (∑ j, b j * f j) := by
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [mul_left_comm _ u, mul_left_comm _ v]

omit [Fintype A] in
/-- Preserve one nonzero evaluation while imposing equations one at a
time. Only the equations and the returned vector need bounded height.
The second induction call tests the remaining system on a modified
functional, so no height bound on that functional is required. -/
theorem kernelSet185 {X : ℝ} (hx : 2 ≤ X) (hN : (N:ℝ) ≤ X)
    (k : ℕ) (f : A → Fin N → E) (hf : ∀ i j, box185 (X^k) (f i j))
    (s : Finset A) (g : Fin N → E)
    (h : ∃ z : Fin N → E, (∀ i ∈ s, (∑ j, z j * f i j) = 0) ∧
      (∑ j, z j * g j) ≠ 0) :
    ∃ z : Fin N → E, (∀ j, box185 (X^(degree185 k s.card)) (z j)) ∧
      (∀ i ∈ s, (∑ j, z j * f i j) = 0) ∧ (∑ j, z j * g j) ≠ 0 := by
  have hx' : 1 ≤ X := by linarith
  induction s using Finset.induction_on generalizing g with
  | empty =>
    obtain ⟨x,_,hg⟩ := h
    obtain ⟨t,ht⟩ : ∃ t, g t ≠ 0 := by
      by_contra! he
      exact hg (by simp [he])
    refine ⟨fun j => if t = j then 1 else 0,fun j => ?_,by simp,?_⟩
    · change box185 (X ^ degree185 k (∅ : Finset A).card) (if t = j then (1:E) else 0)
      split
      · exact one185 (one_le_pow₀ hx')
      · exact zero185 (pow_nonneg (zero_le_one.trans hx') _)
    · simpa [ite_mul] using ht
  | @insert i s hi ih =>
    obtain ⟨x,hx₀,hxg⟩ := h
    have hs (r : A) (hr : r ∈ s) := hx₀ r (Finset.mem_insert_of_mem hr)
    have hxi := hx₀ i (Finset.mem_insert_self i s)
    obtain ⟨a,ha,ha₀,hag⟩ := ih g ⟨x,hs,hxg⟩
    rw [Finset.card_insert_of_notMem hi, degree185]
    let u := ∑ j, a j * f i j
    by_cases hu : u = 0
    · refine ⟨a,fun j => mono185 (ha j) (pow_le_pow_right₀ hx' (by omega)),?_,hag⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact hu
      · exact ha₀ r hr
    let v := ∑ j, a j * g j
    let g' (j : Fin N) := u * g j - v * f i j
    have hxg' : (∑ j, x j * g' j) ≠ 0 := by
      unfold g'
      rw [kernelRight185,hxi,mul_zero,sub_zero]
      exact mul_ne_zero hu hxg
    obtain ⟨b,hb,hb₀,hbg⟩ := ih g' ⟨x,hs,hxg'⟩
    let w := ∑ j, b j * f i j
    refine ⟨fun j => u * b j - w * a j,?_,?_,?_⟩
    · exact kernelCross185 hx hN _ ha hb (fun j =>
        mono185 (hf i j) (pow_le_pow_right₀ hx' (degreeBase185 k s.card)))
    · intro r hr
      rw [kernelLeft185]
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact sub_eq_zero.mpr (mul_comm u w)
      · rw [ha₀ r hr,hb₀ r hr,mul_zero,mul_zero,sub_self]
    · unfold g' at hbg
      rw [kernelRight185] at hbg
      rw [kernelLeft185,mul_comm w]
      exact hbg

/-- A bounded integral witness for a homogeneous system. The test g
is unrestricted, and all rank and dimension edge cases are included. -/
theorem kernel185 {X : ℝ} (hx : 2 ≤ X) (hN : (N:ℝ) ≤ X)
    (k : ℕ) (f : A → Fin N → E) (hf : ∀ i j, box185 (X^k) (f i j))
    (g : Fin N → E)
    (h : ∃ z : Fin N → E, (∀ i, (∑ j, z j * f i j) = 0) ∧ (∑ j, z j * g j) ≠ 0) :
    ∃ z : Fin N → E, (∀ j, box185 (X^(degree185 k (Fintype.card A))) (z j)) ∧
      (∀ i, (∑ j, z j * f i j) = 0) ∧ (∑ j, z j * g j) ≠ 0 := by
  simpa only [Finset.card_univ,Finset.mem_univ,forall_true_left] using
    kernelSet185 hx hN k f hf Finset.univ g
      (by simpa only [Finset.mem_univ,forall_true_left] using h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.kernelLeft185
#print axioms Erdos366.Skeleton.Neutral.kernelRight185
#print axioms Erdos366.Skeleton.Neutral.kernelSet185
#print axioms Erdos366.Skeleton.Neutral.kernel185
