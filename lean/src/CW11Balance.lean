import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

namespace Erdos366.DigitLifts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open NumberField NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone

/-- Move a nonzero element of absolute norm at most one into a bounded
region with a single unit, simultaneously for all embeddings. -/
theorem cone_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : K, z ≠ 0 → mixedEmbedding.norm (mixedEmbedding K z) ≤ 1 →
      ∃ u : (𝓞 K)ˣ, ∀ σ : K →+* ℂ, ‖σ (((u : 𝓞 K) : K) * z)‖ ≤ C := by
  classical
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (isBounded_normLeOne K)
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro z hz hz'
  have nz : mixedEmbedding.norm (mixedEmbedding K z) ≠ 0 :=
    (norm_eq_zero_iff' (Set.mem_range_self z)).not.mpr
      (fun h => hz ((mixedEmbedding_injective K) (h.trans (map_zero _).symm)))
  obtain ⟨u,hu⟩ := exists_unit_smul_mem nz
  let x : K := ((u : 𝓞 K) : K) * z
  have ok : mixedEmbedding K x ∈ normLeOne K := by
    rw [show mixedEmbedding K x = u • mixedEmbedding K z by
      dsimp only [x]
      rw [map_mul, unitSMul_smul]]
    exact mem_normLeOne.mpr ⟨hu, (norm_unit_smul u _).le.trans hz'⟩
  refine ⟨u,fun σ => ?_⟩
  have hb := hB _ ok
  rw [norm_eq_sup'_normAtPlace] at hb
  have h := (Finset.le_sup' (fun w => normAtPlace w (mixedEmbedding K x))
    (Finset.mem_univ (InfinitePlace.mk σ))).trans hb
  rw [normAtPlace_apply] at h
  exact h.trans (le_max_right _ _)

theorem inverse_small {K : Type} [Field K] [NumberField K] {b : 𝓞 K} (hb : b ≠ 0) :
    mixedEmbedding.norm (mixedEmbedding K (b : K)⁻¹) ≤ 1 := by
  have hi : Algebra.norm ℤ b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb
  have lo : 1 ≤ |Algebra.norm ℚ (b : K)| := by
    rw [← Algebra.coe_norm_int]
    exact_mod_cast Int.one_le_abs hi
  rw [norm_eq_norm, Algebra.norm_inv, abs_inv]
  exact_mod_cast inv_le_one_of_one_le₀ lo

/-- If a divides a positive rational integer p, choose an associate of a
whose absolute value at every embedding is at most a field constant times p.
The unit depends on a and p, but not on the chosen embedding. -/
theorem balanced_divisors (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : ℕ), 0 < p → ∀ a : 𝓞 K, a ∣ (p : 𝓞 K) →
      ∃ u : (𝓞 K)ˣ, ∀ σ : K →+* ℂ, ‖σ (↑((u : 𝓞 K) * a) : K)‖ ≤ C * p := by
  obtain ⟨C,hC,move⟩ := cone_bound K
  refine ⟨C,hC,?_⟩
  intro p hp a dvd
  obtain ⟨b,hb⟩ := dvd
  have h0 : b ≠ 0 := by
    intro h
    exact (Nat.cast_ne_zero.mpr hp.ne' : (p : 𝓞 K) ≠ 0) (by rw [hb,h,mul_zero])
  have nz : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr h0
  obtain ⟨u,hu⟩ := move _ (inv_ne_zero nz) (inverse_small h0)
  have hprod : (p : K) = (a : K) * (b : K) := by
    simpa only [map_natCast,map_mul] using congrArg (algebraMap (𝓞 K) K) hb
  refine ⟨u,fun σ => ?_⟩
  have e : (↑((u : 𝓞 K) * a) : K) = ((↑(u : 𝓞 K) : K) * (b : K)⁻¹) * p := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_mul, hprod, mul_assoc,
      mul_left_comm ((b : K)⁻¹) (a : K), inv_mul_cancel₀ nz, mul_one]
  rw [e,map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (hu σ) (Nat.cast_nonneg _)

end
end Erdos366.DigitLifts
