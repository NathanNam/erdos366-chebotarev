import TwelveNorm
import TwelveGroup
import CostSufficient

namespace Global366.Twelve
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real NumberField Polynomial IntermediateField Module
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {E : Type} [Field E] [NumberField E] {Z u : E} {a : ℕ} {p : Nat.Primes}
variable {S : Finset Nat.Primes}

def supported (S : Finset Nat.Primes) (a : ℕ) : ℕ :=
  ∏ p ∈ S, p.val ^ ((R a).factorization p.val)

theorem supported_pos (S : Finset Nat.Primes) (a : ℕ) : 0 < supported S a :=
  prod_pos (fun p _ => pow_pos p.prop.pos _)

theorem supported_log (S : Finset Nat.Primes) (a : ℕ) :
    log (supported S a) = ∑ p ∈ S, ((R a).factorization p.val:ℝ) * log p.val := by
  unfold supported
  rw [Nat.cast_prod,Real.log_prod]
  · simp only [Nat.cast_pow,Real.log_pow]
  · intro p _
    exact Nat.cast_ne_zero.mpr (pow_pos p.prop.pos _).ne'

theorem seven_exact (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (p : Nat.Primes) :
    partAt 7 (1-u) (Z-Z^2*u) p = 6*heightAt (1-u) (Z-Z^2*u) p +
      ((R a).factorization p.val:ℝ) / 8 * log p.val := by
  rw [seven_place hz hn,seven_mean ha hu,sub_neg_eq_add]

theorem seven_total (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    (S : Finset Nat.Primes) :
    (∑ p ∈ S, partAt 7 (1-u) (Z-Z^2*u) p) =
      6 * finiteHeight S (1-u) (Z-Z^2*u) + log (supported S a)/8 := by
  simp only [seven_exact ha hz hu hn,sum_add_distrib,← mul_sum,div_mul_eq_mul_div,
    ← sum_div,finiteHeight,supported_log,heightAt]

theorem support_limit (ha : 2^60 ≤ a) (hz : Z^2+Z+1=0)
    (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (hn : Nonrational (1-u) (Z-Z^2*u))
    {T : Family E} (ht : admissible (arithSet a) (1-u) (Z-Z^2*u) T) :
    4/15 * log (Cost.singleProduct a) - 0.00905375 * log (supported (arithSet a) a) ≤
      ∑ p ∈ arithSet a, localBalance (1-u) (Z-Z^2*u) T p := by
  have h := sum_le_sum (s:=arithSet a) fun _ hp => Cost.prime_lower ha hz hu hn ht hp
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← Cost.single_log,seven_total ha hz hu hn] at h
  have hf : finiteHeight (arithSet a) (1-u) (Z-Z^2*u) ≤ 0 :=
    sum_nonpos (fun p _ => cover_finite hz hu p)
  linarith only [hf,h]

#check seven_exact
#check seven_total

end
end Global366.Twelve
open Global366.Twelve
#print axioms supported
#print axioms supported_pos
#print axioms supported_log
#print axioms seven_exact
#print axioms seven_total
#print axioms support_limit
