import TwelveTotal

namespace Global366.Twelve
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real NumberField Polynomial IntermediateField Module
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {a : ℕ}

theorem supported_le (a : ℕ) :
    log (supported (arithSet a) a) ≤ log (R a) := by
  let U := primes a (a-1) ∪ (R a).primeFactors
  have hu : ∀ p ∈ U, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact prime_mem h
    · exact (Nat.mem_primeFactors.mp h).1
  have he := Weighted93.log_sum (R_pos a) (S:=U) subset_union_right hu
  rw [supported_log,← he]
  have hh : (∑ p ∈ arithSet a, ((R a).factorization p.val:ℝ)*log p.val) =
      ∑ p ∈ primes a (a-1), ((R a).factorization p:ℝ)*log p :=
    Finset.sum_subtype_of_mem (fun p => ((R a).factorization p:ℝ)*log p) (fun _ h => prime_mem h)
  rw [hh]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg i))

theorem poly_upper (ha : 2^60 ≤ a) : R a < 2^80 * a^2 := by
  unfold R Q
  have h : 2^60 * a ≤ a^2 := by rw [sq]; exact Nat.mul_le_mul_right a ha
  omega

theorem coarse_log (ha : 2^60 ≤ a) :
    log (supported (arithSet a) a) < 80*log 2 + 2*log a := by
  have h := log_lt_log (by exact_mod_cast R_pos a : 0 < (R a:ℝ))
    (by exact_mod_cast poly_upper ha : (R a:ℝ) < (2:ℝ)^80 * a^2)
  have ha' : 0 < (a:ℝ) := by exact_mod_cast (show 0<a by omega)
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  exact (supported_le a).trans_lt h

theorem size_filter (ha : 2^100 ≤ a) : 2^220 * supported (arithSet a) a < a^5 := by
  have hl := supported_le a
  have hs : supported (arithSet a) a ≤ R a := by
    have hr := (Real.log_le_log_iff (by exact_mod_cast supported_pos (arithSet a) a)
      (by exact_mod_cast R_pos a)).mp hl
    exact_mod_cast hr
  have ht : 2^300 ≤ a^3 := by
    rw [show 300=100*3 by decide,pow_mul]
    exact Nat.pow_le_pow_left ha _
  have h := Nat.mul_lt_mul_of_pos_left (hs.trans_lt (poly_upper (by omega))) (by decide : 0 < 2^220)
  rw [← mul_assoc,← pow_add,show 220+80=300 by decide] at h
  rw [show (5:ℕ)=3+2 by decide,pow_add]
  exact h.trans_le (Nat.mul_le_mul_right _ ht)

end
end Global366.Twelve
open Global366.Twelve
#print axioms supported_le
#print axioms poly_upper
#print axioms coarse_log
#print axioms size_filter
