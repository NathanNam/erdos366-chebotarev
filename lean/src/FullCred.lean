import Consecutive

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
open Real
noncomputable section
set_option autoImplicit false

/-- The derivative term alone bounds the gain, including when it is negative. -/
lemma cred_le {F : Spectral.Flag} {σ q g : ℝ} {hq : 1 < q}
    (h : Credible F σ q hq g) : g ≤ F.d := by
  have hn : 0 ≤ F.w * σ := by
    rcases F.w_nonneg.eq_or_lt with hw | hw
    · rw [← hw, zero_mul]
    exact mul_nonneg hw.le (h.nonneg hw)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hq)
  calc
    (q-1) * g ≤ F.psi (freq q hq) := h.gain.trans (sub_le_self _ hn)
    _ ≤ ∫ t in -log q..0, F.d * exp (-t) := by
      rw [psi_freq]
      exact intervalIntegral.integral_mono_on (neg_nonpos.mpr (log_pos hq).le)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun _ _ ↦ (min_le_right ..).trans (min_le_right ..))
    _ = (q-1) * F.d := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg,
        integral_exp, neg_neg, exp_log (zero_lt_one.trans hq), neg_zero, exp_zero,
        mul_comm F.d]

/-- With zero correction a witness forces a jet bound on a unimodular slope. -/
theorem slope_bound {p : Nat.Primes} {ω z : PadicAlgCl p.val} {g q : ℝ} {hq : 1 < q}
    (h : hex.Witness hq ω z g) (hc : hex.corr ω z = 0) :
    ∃ F : Spectral.Flag, F.pivot (hex.row ω z) ≠ 0 ∧
      JBound (F.slope (hex.row ω z)) 0 (min 0 g) := by
  obtain ⟨F, hfit, hcred, _⟩ := h.2
  have hl := log_prime_pos p.val
  have hg := cred_le hcred
  rw [hc, mul_zero, sub_zero] at hg
  exact ⟨F, hfit.1, hfit.2.mono (div_nonneg F.c_nonneg hl.le)
    ((min_le_right 0 g).trans ((le_div_iff₀ hl).mpr hg))⟩

end
end Full366

#print axioms Full366.cred_le
#print axioms Full366.slope_bound
