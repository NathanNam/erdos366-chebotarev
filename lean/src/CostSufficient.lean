import CostSingles
import CostSevenTotal

/-! Unconditional one-mark estimates on an infinite range of parameters.
The product uses only primes occurring exactly once in a-1 above 3. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

namespace Cost
open Real
variable {Z u x y : E} {a m : ℕ} {T : Family E} {r₁ r₃ : ℝ}

theorem prime_lower (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : admissible (arithSet a) (1-u) (Z-Z^2*u) T)
    (hmem : p ∈ arithSet a) :
    4/15 * log (single a p) - 0.07243 * partAt 7 (1-u) (Z-Z^2*u) p ≤
      localBalance (1-u) (Z-Z^2*u) T p := by
  have hfin := mul_nonpos_of_nonneg_of_nonpos (by norm_num [coef] : 0≤coef)
    (cover_finite hz hu p)
  rw [single]
  split
  · next h =>
    obtain ⟨hp,hm⟩ := h
    rw [localBalance_eq ha hz hu hn (away ha hm) hp]
    have h7 : 0 ≤ partAt 7 (1-u) (Z-Z^2*u) p :=
      sum_nonneg fun f _ => detAt_nonneg hn f p
    linarith only [h7,single_le ha hp hm hz hu hn (ht p hmem)]
  · rw [Nat.cast_one,log_one,localBalance,residual]
    linarith only [cost_prime_separate hn ht hmem,hfin]

theorem aggregate (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u))
    (ht : admissible (arithSet a) (1-u) (Z-Z^2*u) T) :
    let x := 1-u
    let y := Z-Z^2*u
    4/15 * log (singleProduct a) - 0.07243*6*(projective x y+1.05) ≤
      ∑ p ∈ arithSet a, localBalance x y T p := by
  have h := sum_le_sum (s:=arithSet a) fun _ hp => prime_lower ha hz hu hn ht hp
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← single_log] at h
  dsimp only
  linarith only [h,cost_total_seven hn (arithSet a)]

variable [IsGalois ℚ E]

theorem spectral_error (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ) (hk : InCoverField (-(a:ℤ)) E)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (ho : Off (arithSet a) (1-u) (Z-Z^2*u))
    (ht : admissible (arithSet a) (1-u) (Z-Z^2*u) T) :
    let x := 1-u
    let y := Z-Z^2*u
    gain (arithSet a) T - Target x y (arithSet a) <
      0.03878*log a + 2.06 - 4/15 * log (singleProduct a) := by
  let x := 1-u
  let y := Z-Z^2*u
  have h := aggregate ha hz hu hn ht
  have he := residual_sum ha hz hu hn T
  have hf : projective x y ≤ log a/24 + log 2/4 + log 3/4 + 0.005 := by
    have h0 : projective x y ≤ arch a 0/2 := by
      rw [← exact_cover_arch ha e hk hz hu]
      exact add_le_of_nonpos_right (tsum_nonpos (cover_finite hz hu))
    linarith only [h0,arch_upper (b:=0) ha]
  have heq : (∑ p ∈ arithSet a, localBalance x y T p) =
      threshold a x y + relaxedTarget a x y (arithSet a) - gain (arithSet a) T := by
    rw [threshold]
    unfold localBalance
    rw [sum_sub_distrib,← mul_sum]
    have eq : (∑ p ∈ arithSet a, heightAt x y p) = finiteHeight (arithSet a) x y := rfl
    rw [eq]
    change (∑ p ∈ arithSet a, residual x y T p) = _ at he
    linarith only [he]
  have hw : threshold a x y < baseLine a + 1.3555 := (threshold_window ha e hk hz hu hn ho).2
  rw [baseLine,coef] at hw
  rw [relaxedTarget] at heq
  dsimp only [x,y] at heq hf hw
  dsimp only
  linarith only [h,heq,hf,hw,Real.log_two_lt_d9,Spectral93.log_three.2,Real.log_natCast_nonneg a]

theorem sufficient (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ) (hk : InCoverField (-(a:ℤ)) E)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (ho : Off (arithSet a) (1-u) (Z-Z^2*u))
    (ht : admissible (arithSet a) (1-u) (Z-Z^2*u) T)
    (hs : 0.14543*log a + 7.725 ≤ log (singleProduct a)) :
    gain (arithSet a) T ≤ Target (1-u) (Z-Z^2*u) (arithSet a) := by
  linarith only [spectral_error ha e hk hz hu hn ho ht,hs,Real.log_natCast_nonneg a]

theorem relaxed_sufficient (ha : 2^60 ≤ a) (e : E →ₐ[ℚ] ℂ) (hk : InCoverField (-(a:ℤ)) E)
    (hz : Z^2+Z+1=0) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (hn : Nonrational (1-u) (Z-Z^2*u)) (ho : Off (arithSet a) (1-u) (Z-Z^2*u))
    (ht : admissible (arithSet a) (1-u) (Z-Z^2*u) T)
    (hs : 0.03878*log a + 2.009 - tail200 a ≤ 4/15 * log (singleProduct a)) :
    gain (arithSet a) T ≤ relaxedTarget a (1-u) (Z-Z^2*u) (arithSet a) := by
  rw [relaxedTarget]
  linarith only [spectral_error ha e hk hz hu hn ho ht,hs]

end Cost
end
end Global366

#print axioms Global366.Cost.aggregate
#print axioms Global366.Cost.spectral_error
#print axioms Global366.Cost.sufficient
#print axioms Global366.Cost.relaxed_sufficient
