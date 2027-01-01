import SK186Budget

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

open Real Filter

/-- All growth inequalities needed before the matrix and the
auxiliary primes are chosen. -/
theorem size186 (m d l : ℕ) (c u : ℝ) :
    ∀ᶠ G : ℕ in atTop,
      let Z := exp ((G:ℝ)^2)
      let H := Z^(d+3)
      let Q := exp ((G:ℝ)^3)
      let δ := ((G:ℝ)+1)⁻¹
      2 ≤ Z ∧ c ≤ Z ∧ u ≤ Z ∧ Z ≤ H ∧ H ≤ Q ∧ Z^3 ≤ H ∧ Z^d ≤ H ∧
      (m:ℝ) ≤ Z ∧ (l:ℝ) ≤ Z ∧ (Fintype.card (Equiv.Perm (Fin m)):ℝ) ≤ Z ∧
      0 ≤ δ ∧ (m:ℝ)*δ < 1 ∧ H^5 ≤ Q*δ := by
  have ht : Tendsto (fun G : ℕ => (G:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 2),ht.eventually (eventually_ge_atTop c),
    ht.eventually (eventually_ge_atTop u),ht.eventually (eventually_ge_atTop (m:ℝ)),
    ht.eventually (eventually_ge_atTop (l:ℝ)),
    ht.eventually (eventually_ge_atTop (Fintype.card (Equiv.Perm (Fin m)):ℝ)),
    ht.eventually (eventually_ge_atTop (5*((d:ℝ)+3)+1))] with G hg hc hu hm hl hf hd
  let Z := exp ((G:ℝ)^2)
  let H := Z^(d+3)
  let Q := exp ((G:ℝ)^3)
  have hg₁ : 1 ≤ (G:ℝ) := by linarith
  have ht : (G:ℝ)+1 ≤ Z := by
    apply le_trans _ (add_one_le_exp _)
    nlinarith
  have hz : (G:ℝ) ≤ Z := by linarith
  have h₁ := hg₁.trans hz
  have hh : Z ≤ H := by
    simpa only [pow_one] using pow_le_pow_right₀ h₁ (show 1 ≤ d+3 by omega)
  have hq : H^5 * Z ≤ Q := by
    change (exp ((G:ℝ)^2)^(d+3))^5 * exp ((G:ℝ)^2) ≤ _
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (G:ℝ))]
  have hH := h₁.trans hh
  have hp : 0 < H := zero_lt_one.trans_le hH
  have hHQ : H ≤ Q := by
    refine le_trans ?_ hq
    apply le_trans _ (le_mul_of_one_le_right (pow_nonneg hp.le 5) h₁)
    simpa only [pow_one] using pow_le_pow_right₀ hH (show 1 ≤ (5:ℕ) by decide)
  refine ⟨hg.trans hz,hc.trans hz,hu.trans hz,hh,hHQ,pow_le_pow_right₀ h₁ (by omega),
    pow_le_pow_right₀ h₁ (by omega),hm.trans hz,hl.trans hz,hf.trans hz,by positivity,?_,?_⟩
  · rw [← div_eq_mul_inv,div_lt_iff₀ (by positivity)]
    linarith
  · rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left ht (pow_nonneg hp.le 5)).trans hq

omit [Fintype A] in
theorem raise186 {W : Matrix (Fin N) A (𝓞 E)} {X Y : ℝ}
    (h : boundedEntries W X) (hle : X ≤ Y) : boundedEntries W Y :=
  fun i j σ => (h i j σ).trans hle

theorem lastLog186 (k G : ℕ) {C t : ℝ} (hC : 0 < C)
    (h : t ≤ (exp ((G:ℝ)^3)^5)^k) :
    log (max 1 t) ≤ (C + 5*k) * (G:ℝ)^3 := by
  have he : 1 ≤ exp ((G:ℝ)^3) := one_le_exp_iff.mpr (by positivity)
  have ht := max_le (one_le_pow₀ (one_le_pow₀ he)) h
  refine (log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ht).trans ?_
  rw [Real.log_pow,Real.log_pow,Real.log_exp]
  push_cast
  linarith only [mul_nonneg hC.le (show 0 ≤ (G:ℝ)^3 by positivity)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.size186
#print axioms Erdos366.Skeleton.Neutral.raise186
#print axioms Erdos366.Skeleton.Neutral.lastLog186
