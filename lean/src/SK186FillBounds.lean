import SK186FillCore
import OAI.NumberTheory.Beal.Calibration.LatticeApproximation
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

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

open scoped ComplexConjugate

def fillEval186 (σ : E →ₐ[ℚ] ℂ) : 𝓞 E →+* ℂ :=
  σ.toRingHom.comp (algebraMap (𝓞 E) E)

def fillAbs186 : AbsoluteValue ℂ ℝ where
  toFun := norm
  map_mul' := norm_mul
  nonneg' := norm_nonneg
  eq_zero' _ := norm_eq_zero
  add_le' := norm_add_le

theorem fillPower186 (C : ℝ) : ∃ k : ℕ, ∀ Z : ℝ, 2 ≤ Z → C ≤ Z^k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
  exact ⟨k, fun _ hZ => hk.le.trans (pow_le_pow_left₀ zero_le_two hZ k)⟩

theorem fillPlus186 {Z : ℝ} (hZ : 2 ≤ Z) (m n : ℕ) :
    Z^m + Z^n ≤ Z^(m+n+1) := by
  have ho : 1 ≤ Z := one_le_two.trans hZ
  calc
    _ ≤ Z^(m+n) + Z^(m+n) :=
      add_le_add (pow_le_pow_right₀ ho (by omega)) (pow_le_pow_right₀ ho (by omega))
    _ ≤ _ := by
      rw [← mul_two,pow_succ]
      exact mul_le_mul_of_nonneg_left hZ (pow_nonneg (zero_le_one.trans ho) _)

theorem fillNormDet186 [DecidableEq A] (T : Matrix A A (𝓞 E))
    {Z : ℝ} (hT : boundedEntries T Z) (σ : E →ₐ[ℚ] ℂ) :
    ‖fillEval186 σ T.det‖ ≤ (Nat.factorial (Fintype.card A) : ℝ) * Z^(Fintype.card A) := by
  rw [RingHom.map_det,← nsmul_eq_mul]
  exact Matrix.det_le (abv := fillAbs186) (A := (fillEval186 σ).mapMatrix T)
    (fun i j => hT i j σ)

theorem fillNormDot186 (a b : Fin N → 𝓞 E) (σ : E →ₐ[ℚ] ℂ)
    {Z W : ℝ}
    (ha : ∀ i, ‖fillEval186 σ (a i)‖ ≤ Z) (hb : ∀ i, ‖fillEval186 σ (b i)‖ ≤ W) :
    ‖fillEval186 σ (∑ i, a i * b i)‖ ≤ (N : ℝ) * (Z * W) := by
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin N, Z * W := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul,norm_mul]
      exact mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i))
    _ = _ := by simp

theorem fillRadius186 (R : Matrix (Fin N) (Fin N) (𝓞 E)) (q : Fin N → ℕ)
    (hq : ∀ i, (q i).Prime)
    (ht : ∀ i j, i < j → R i j = 0) (hd : ∀ i, R i i = (q i : 𝓞 E))
    {Z : ℝ} (hR : boundedEntries R Z) (σ : E →ₐ[ℚ] ℂ) :
    1 ≤ ‖fillEval186 σ R.det‖ ∧ ‖fillEval186 σ R.det‖ ≤ Z^N := by
  rw [fillDet186 R q ht hd,map_prod,norm_prod]
  constructor
  · apply Finset.one_le_prod₀
    intro i _
    rw [map_natCast,Complex.norm_natCast]
    exact_mod_cast (hq i).one_lt.le
  · calc
      _ ≤ ∏ _i : Fin N, Z := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        rw [← hd]
        exact hR i i σ
      _ = _ := by simp

/-- A single cover radius for the ring of integers, independent of
the modulus and the residue, controls a simultaneous representative
at every complex embedding. -/
theorem fillRound186 (K : Type) [Field K] [NumberField K] :
    ∃ k : ℕ, ∀ (Z : ℝ), 2 ≤ Z → ∀ (D a : 𝓞 K),
      (∀ σ : K →ₐ[ℚ] ℂ, 1 ≤ ‖fillEval186 σ D‖) →
      ∃ y : 𝓞 K, ∀ σ : K →ₐ[ℚ] ℂ,
        ‖fillEval186 σ (a - D * y)‖ ≤ ‖fillEval186 σ D‖ * Z^k := by
  obtain ⟨C,hC⟩ := OAI.NumberTheory.Beal.ArchApprox.rounding (K := K)
  obtain ⟨k,hk⟩ := fillPower186 C
  refine ⟨k,fun Z hZ D a hD => ?_⟩
  obtain ⟨y,hy⟩ := hC (fun σ => σ (a : K) / σ (D : K)) (by
    intro σ
    rw [map_div₀]
    rfl)
  refine ⟨y,fun σ => ?_⟩
  let f := fillEval186 σ
  have hn : f D ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hD σ))
  have he : f (a - D*y) = f D * (f a / f D - f y) := by
    rw [map_sub,map_mul,mul_sub,mul_div_cancel₀ _ hn]
  change ‖f (a - D*y)‖ ≤ ‖f D‖ * Z^k
  rw [he,norm_mul,norm_sub_rev]
  exact mul_le_mul_of_nonneg_left ((hy σ.toRingHom).trans (hk Z hZ)) (norm_nonneg _)

/-- A determinant functional with the chosen diagonal product D.
The single scalar correction needed after rounding is controlled by
the determinant evaluated on the reduced vector. -/
theorem fillCorrect186 (σ : E →ₐ[ℚ] ℂ) (D a c : 𝓞 E)
    (hd : 1 ≤ ‖fillEval186 σ D‖) (he : c + D*a = 1) :
    ‖fillEval186 σ a‖ ≤ 1 + ‖fillEval186 σ c‖ := by
  let f := fillEval186 σ
  calc
    _ ≤ ‖f D‖ * ‖f a‖ := le_mul_of_one_le_left (norm_nonneg _) hd
    _ = ‖f (1-c)‖ := by rw [← norm_mul,← map_mul,← eq_sub_of_add_eq' he]
    _ ≤ _ := by rw [map_sub,map_one]; exact (norm_sub_le _ _).trans (by rw [norm_one])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fillEval186
#print axioms Erdos366.Skeleton.Neutral.fillAbs186
#print axioms Erdos366.Skeleton.Neutral.fillPower186
#print axioms Erdos366.Skeleton.Neutral.fillPlus186
#print axioms Erdos366.Skeleton.Neutral.fillNormDet186
#print axioms Erdos366.Skeleton.Neutral.fillNormDot186
#print axioms Erdos366.Skeleton.Neutral.fillRadius186
#print axioms Erdos366.Skeleton.Neutral.fillRound186
#print axioms Erdos366.Skeleton.Neutral.fillCorrect186
