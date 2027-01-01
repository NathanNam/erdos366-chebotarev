import SK186Read

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Finset InnerProductSpace

def pad186 (B : Type) {A : Type} (x : EuclideanSpace ℂ A) :
    EuclideanSpace ℂ (A ⊕ B) := WithLp.toLp 2 (Sum.elim (fun a => x a) (fun _ => 0))

theorem normPad186 (x : EuclideanSpace ℂ A) :
    ‖pad186 B x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type]
  simp [pad186]

theorem innerPad186 (x y : EuclideanSpace ℂ A) :
    inner ℂ (pad186 B x) (pad186 B y) = inner ℂ x y := by
  simp [PiLp.inner_apply,Fintype.sum_sum_type,pad186]

def idealRow186 (B : Type) {A : Type} [Fintype A] (r : Fin N → EuclideanSpace ℂ A)
    (q : Fin N → ℕ) (i : Fin N) : EuclideanSpace ℂ (A ⊕ B) :=
  (q i : ℂ) • pad186 B (gramSchmidt ℂ r i)

theorem idealOrth186 (r : Fin N → EuclideanSpace ℂ A) (q : Fin N → ℕ)
    (i j : Fin N) (h : i ≠ j) :
    inner ℂ (idealRow186 B r q i) (idealRow186 B r q j) = 0 := by
  rw [idealRow186,idealRow186,inner_smul_left,inner_smul_right,innerPad186,
    gramSchmidt_orthogonal ℂ r h,mul_zero,mul_zero]

theorem idealNorm186 (r : Fin N → EuclideanSpace ℂ A) (q : Fin N → ℕ)
    (i : Fin N) :
    ‖idealRow186 B r q i‖ = (q i:ℝ) * ‖gramSchmidt ℂ r i‖ := by
  rw [idealRow186,norm_smul,normPad186,Complex.norm_natCast]

theorem shortResidual186 (r : Fin N → EuclideanSpace ℂ A) (i : Fin N) :
    ‖gramSchmidt ℂ r i‖ ≤ ‖r i‖ := by
  rw [← logResidual]
  let V := Submodule.span ℂ {z | ∃ j, j < i ∧ z = r j}
  simpa only [dist_zero_right] using
    (Metric.infDist_le_dist_of_mem (x := r i) (s := (V : Set (EuclideanSpace ℂ A)))
      (Submodule.zero_mem V))

theorem independent186 (r : Fin N → EuclideanSpace ℂ A) {H : ℝ}
    (h : ∀ (c : Fin N → ℂ) (i : Fin N), ‖c i‖ ≤ H * ‖∑ j, c j • r j‖) :
    LinearIndependent ℂ r := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  simpa only [hc,norm_zero,mul_zero,norm_le_zero_iff] using h c i

theorem readings186 (M : Matrix (Fin N) A (𝓞 E)) (s : A → ℝ)
    {Z : ℝ} (hz : 1 ≤ Z) (hn : (Fintype.card A:ℝ) ≤ Z)
    (hM : boundedEntries M Z) (hs : ∀ a, |s a| ≤ Z)
    (σ : E →ₐ[ℚ] ℂ) (i : Fin N) :
    ‖arr186 M s σ i‖ ≤ Z^3 := by
  have hp := zero_le_one.trans hz
  refine (space186 _ (mul_nonneg hp hp) ?_).trans ?_
  · intro a
    change ‖σ (M i a : E) * (s a : ℂ)‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hM i a σ) (hs a) (abs_nonneg _) hp
  · rw [show Z ^ 3 = Z*(Z*Z) by ring]
    exact mul_le_mul_of_nonneg_right hn (mul_nonneg hp hp)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pad186
#print axioms Erdos366.Skeleton.Neutral.normPad186
#print axioms Erdos366.Skeleton.Neutral.innerPad186
#print axioms Erdos366.Skeleton.Neutral.idealRow186
#print axioms Erdos366.Skeleton.Neutral.idealOrth186
#print axioms Erdos366.Skeleton.Neutral.idealNorm186
#print axioms Erdos366.Skeleton.Neutral.shortResidual186
#print axioms Erdos366.Skeleton.Neutral.independent186
#print axioms Erdos366.Skeleton.Neutral.readings186
