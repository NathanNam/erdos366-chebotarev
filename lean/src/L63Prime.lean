import L63Shift
namespace Global366.Jet.L63
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
open OAI.NumberTheory.Transcendence.Arith.Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} (F : Fontaine p)

theorem scale_pos (p : Nat.Primes) (s : ℤ) : 0 < (p.val : ℝ) ^ s := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  positivity

theorem prime_lift (s : ℤ) :
    ∃ P ∈ F.T, P ≠ 0 ∧ evalA F s P = (p.val : ℂ_[p]) ∧
      0 < ord p (F.θ P) ∧ (p.val : ℝ)^s * ord p (F.θ P) = 1 := by
  obtain ⟨P,hP,he⟩ := lift_value F s (p.val:ℂ_[p]) (norm_p_lt_one p _).le
  have hn : P ≠ 0 := by
    intro h
    exact (norm_pos_iff.mp (Fontaine.normP_pos p)) (he.symm.trans (by rw [h,map_zero]))
  have heq : (p.val:ℝ)^s * ord p (F.θ P) = 1 := by
    rw [← shift_order F s hP, he, ord, norm_p, Real.log_inv, neg_neg,
      div_self (L62.log_pos p).ne']
  exact ⟨P,hP,hn,he,pos_of_mul_pos_right (by rw [heq]; exact one_pos) (scale_pos p s).le,heq⟩

theorem ord_power (n : ℕ) (a : F.A) :
    ord p (F.θ (a^n)) = (n:ℝ) * ord p (F.θ a) := by
  rw [map_pow, ord, ord, norm_pow, Real.log_pow, ← mul_neg, mul_div_assoc]

/-- The upper bound is precisely the condition needed to absorb P^n. -/
theorem lift_divisible (s : ℤ) {t : F.A} (ht : t ∈ F.T) (ht0 : t ≠ 0)
    {n : ℕ} (h : (p.val : ℝ)^s * ord p (F.θ t) ≤ (n:ℝ)) :
    ∃ P ∈ F.T, evalA F s P = (p.val:ℂ_[p]) ∧ t ∣ P^n := by
  obtain ⟨P,hP,hP0,he,_,hscale⟩ := prime_lift F s
  refine ⟨P,hP,he,teich_dvd F ht ht0 (F.T.pow_mem hP _) (pow_ne_zero n hP0) ?_⟩
  apply (mul_le_mul_iff_right₀ (scale_pos p s)).mp
  rw [ord_power, mul_left_comm, hscale, mul_one]
  exact h

end
end Global366.Jet.L63
