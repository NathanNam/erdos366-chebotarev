import SK139DepthReverse
import SK159LogVolume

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

open Finset Matrix

/-- A rowwise Leibniz bound with one free weight per row. -/
theorem leibniz186 (M : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℝ)
    (h : ∀ i j, ‖M i j‖ ≤ w i) :
    ‖M.det‖ ≤ Fintype.card (Equiv.Perm (Fin N)) * ∏ i, w i := by
  have hs (u : ℤˣ) (z : ℂ) : ‖u • z‖ = ‖z‖ := by
    rcases Int.units_eq_one_or u with rfl|rfl <;> simp [Units.smul_def]
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hh (σ : Equiv.Perm (Fin N)) :
      ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ ∏ i, w i := by
    rw [hs,norm_prod,← Equiv.prod_comp σ w]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)
  simpa using sum_le_sum (s := univ) fun σ _ => hh σ

theorem detNorm186 {Z : ℝ} (hZ : (Fintype.card (Equiv.Perm (Fin N)):ℝ) ≤ Z)
    (M : Matrix (Fin N) (Fin N) ℂ) (h : ∀ i j, ‖M i j‖ ≤ Z) :
    ‖M.det‖ ≤ Z^(N+1) := by
  refine (leibniz186 M (fun _ => Z) h).trans ?_
  have hz : 0 ≤ Z := (Nat.cast_nonneg _).trans hZ
  simp only [prod_const,card_univ,Fintype.card_fin,pow_succ']
  exact mul_le_mul_of_nonneg_right hZ (pow_nonneg hz _)

/-- Cramer's identity used as a norm inequality. Only the one
replaced row pays the cost U. -/
theorem detRead186 {Z : ℝ} (hz : 1 ≤ Z)
    (hZ : (Fintype.card (Equiv.Perm (Fin N)):ℝ) ≤ Z)
    (M : Matrix (Fin N) (Fin N) ℂ) (h : ∀ i j, ‖M i j‖ ≤ Z)
    (c : Fin N → ℂ) (U : ℝ) (hu : 0 ≤ U)
    (hc : ∀ j, ‖∑ i, c i * M i j‖ ≤ U) (i : Fin N) :
    ‖c i‖ * ‖M.det‖ ≤ Z^(N+1) * U := by
  let r := ∑ j, c j • M j
  have hm (t j) : ‖(M.updateRow i r) t j‖ ≤ Z * (if t = i then U else 1) := by
    by_cases ht : t = i
    · subst t
      rw [updateRow_self,ite_eq_left rfl]
      have hr : ‖r j‖ ≤ U := by
        simpa only [r,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hc j
      exact hr.trans (le_mul_of_one_le_left hu hz)
    rw [updateRow_ne ht,ite_eq_right ht,mul_one]
    exact h t j
  rw [← norm_mul,← smul_eq_mul,← Matrix.det_updateRow_sum]
  apply (leibniz186 _ _ hm).trans
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  simp only [prod_ite_eq',mem_univ,ite_true,← mul_assoc,pow_succ']
  have hz₀ := zero_le_one.trans hz
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ (pow_nonneg hz₀ _)) hu

theorem detNonzero186 (M : Matrix (Fin N) A (𝓞 E)) (e : Fin N ≃ A)
    (h : Function.Bijective M.mulVec) : (M.submatrix id e).det ≠ 0 := by
  obtain ⟨D,hD⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h.2
  have he := Matrix.submatrix_mul_equiv M D id e id
  rw [hD,Matrix.submatrix_id_id] at he
  have ht := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at ht
  exact left_ne_zero_of_mul (ht.trans_ne one_ne_zero)

theorem normProd186 (z : 𝓞 E) (hz : z ≠ 0) :
    1 ≤ ∏ σ : E →ₐ[ℚ] ℂ, ‖σ (z : E)‖ := by
  have ht : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hz
  have eq : (∏ σ : E →ₐ[ℚ] ℂ, ‖σ (z : E)‖) =
      ‖algebraMap ℚ ℂ (Algebra.norm ℚ (z:E))‖ := by
    rw [Algebra.norm_eq_prod_embeddings,norm_prod]
  rw [eq,← Algebra.coe_norm_int,map_intCast,Complex.norm_intCast]
  have ha : (1:ℤ) ≤ |Algebra.norm ℤ z| := Int.one_le_abs ht
  exact_mod_cast ha

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.leibniz186
#print axioms Erdos366.Skeleton.Neutral.detNorm186
#print axioms Erdos366.Skeleton.Neutral.detRead186
#print axioms Erdos366.Skeleton.Neutral.detNonzero186
#print axioms Erdos366.Skeleton.Neutral.normProd186
