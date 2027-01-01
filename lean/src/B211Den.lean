import C211Tail

namespace Erdos366.Prices.Other
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Gauss
open Erdos366.Prices.Cut Erdos366.Prices.Torus
open NumberField
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K X ν I : Type} [Field K]

/-- Scaling all entries by the same scalar gives its nth power on the
same selected terms. No assertion that the cut itself is unchanged is needed. -/
theorem scale_coeff (S : X → MvPolynomial (Option ν) K) (a : K)
    (n : ℕ) (e : Option ν →₀ ℕ) (x : Fin n → X) :
    coeff (tpow (fun y => MvPolynomial.C a * S y) n) e x =
      a^n * coeff (tpow S n) e x := by
  simp only [coeff, tpow_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← map_pow, MvPolynomial.coeff_C_mul]

/-- Prices 1561–1566. The integer a clears all entries of S.
Then a^n clears any sum of selected coefficients from the nth tensor power. -/
theorem scaled_correction (S : X → MvPolynomial (Option ν) K) (a : ℕ)
    (ha : ∀ x e, IsIntegral ℤ ((a : K) * (S x).coeff e))
    (n : ℕ) (d : ν →₀ ℕ) (B : Finset ℕ) (x : Fin n → X) :
    IsIntegral ℤ ((a : K)^n * correction S n d B x) := by
  rw [correction, Finset.sum_apply, Finset.mul_sum]
  refine (integralClosure ℤ K).sum_mem fun b _ => ?_
  rw [← scale_coeff]
  apply integral_power
  intro y e
  rw [MvPolynomial.coeff_C_mul]
  exact ha y e

variable [NumberField K]

theorem den_coeff [Finite X] [Finite I] (S : I → X → MvPolynomial (Option ν) K) :
    ∃ a : ℕ, 0 < a ∧ ∀ j x e, IsIntegral ℤ ((a : K) * (S j x).coeff e) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite X
  let : Algebra.IsAlgebraic ℤ K :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)⟩
  let F : Finset K := Finset.univ.biUnion fun j : I =>
    Finset.univ.biUnion fun x : X => (S j x).support.image (S j x).coeff
  obtain ⟨a,ha,hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ F
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha, fun j x e => ?_⟩
  by_cases h : (S j x).coeff e = 0
  · rw [h, mul_zero]
    exact isIntegral_zero
  have hz := hi ((S j x).coeff e) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr h, rfl⟩⟩⟩)
  rw [zsmul_eq_mul] at hz
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 a with hp|hn
  · rwa [abs_of_nonneg hp]
  · rw [abs_of_nonpos hn, Int.cast_neg, neg_mul]
    exact hz.neg

/-- One positive integer works for all presentations before taking powers,
choosing exponents or discarding terms, even if a list or support is empty. -/
theorem common_den [Finite X] [Finite I] (S : I → X → MvPolynomial (Option ν) K) :
    ∃ a : ℕ, 0 < a ∧ ∀ j n (d : ν →₀ ℕ) (B : Finset ℕ) (x : Fin n → X),
      IsIntegral ℤ ((a : K)^n * correction (S j) n d B x) := by
  obtain ⟨a,ha,h⟩ := den_coeff S
  exact ⟨a,ha,fun j => scaled_correction (S j) a (h j)⟩

theorem finite_bound (w : FinPlace K) {a n : ℕ} (ha : 0 < a) {z : K}
    (hz : IsIntegral ℤ ((a : K)^n * z)) : w.abv z ≤ (w.abv (a : K))⁻¹ ^ n := by
  have h : w.abv ((a : K)^n * z) ≤ 1 := w.abv_le_one ⟨_,hz⟩
  rw [map_mul, map_pow] at h
  rw [inv_pow, ← one_div]
  exact (le_div_iff₀' (pow_pos (w.abv.pos (Nat.cast_ne_zero.mpr ha.ne')) n)).mpr h

/-- The finite-place unit computation follows A212Finite.unit_of_avoids. -/
theorem outside_bound (w : FinPlace K) {a n : ℕ} (ha : 0 < a) {z : K}
    (hz : IsIntegral ℤ ((a : K)^n * z)) (hp : ¬ w.resPrime.val ∣ a) :
    w.abv z ≤ 1 := by
  have hu : w.abv (a : K) = 1 := by
    simpa [RingOfIntegers.coe_eq_algebraMap] using
      (w.abv_eq_one_iff (a : 𝓞 K)).2 (mt (w.natCast_mem a).1 hp)
  simpa only [hu, inv_one, one_pow] using finite_bound w ha hz

end
end Erdos366.Prices.Other
