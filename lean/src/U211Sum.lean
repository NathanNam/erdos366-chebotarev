import I25End

namespace Erdos366.Prices.Torus
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
variable {G : Functional circleWidth (trivAV A)} {ρ : PairLaws A}
variable {t : ℝ}

/-- A comparison with a single integral test at a single prime supplies
integrability as well as an upper bound on the expected loss. -/
theorem loss_at_prime (hb : Budget G ρ) (ht : 0 < t) (T : Test A)
    (v : FinPlace ℚ) (f : LocalPair A v t → ℝ) (hf : Measurable f)
    {n : ℕ} {e : ℝ}
    (h : ∀ᵐ q ∂(induced ρ ht v : Measure (LocalPair A v t)),
      0 ≤ f q ∧ f q ≤ gap G T q / n + 2 * e) :
    Integrable f (induced ρ ht v : Measure (LocalPair A v t)) ∧
    0 ≤ ∫ q, f q ∂(induced ρ ht v : Measure (LocalPair A v t)) ∧
    (∫ q, f q ∂(induced ρ ht v : Measure (LocalPair A v t))) ≤
      expected G ρ T ht v / n + 2 * e := by
  have hi := ((hb T t ht).1 v).div_const (n : ℝ)
  have hu := hi.add (integrable_const (2 * e))
  have hf' : Integrable f (induced ρ ht v : Measure (LocalPair A v t)) := by
    apply hu.mono' hf.aestronglyMeasurable
    filter_upwards [h] with q hq
    rw [Real.norm_of_nonneg hq.1]
    exact hq.2
  refine ⟨hf', integral_nonneg_of_ae (h.mono fun _ hq => hq.1), ?_⟩
  refine (integral_mono_ae hf' hu (h.mono fun _ hq => hq.2)).trans_eq ?_
  simp only [Pi.add_apply, integral_add hi (integrable_const (2 * e)),
    integral_div, integral_const, probReal_univ, one_smul, expected]

/-- Keep the prime set fixed while sending the tensor power to infinity.
The only additive loss here is twice the per-prime error. -/
theorem finite_sum_loss (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ)
    (hb : Budget G ρ) (ht : 0 < t)
    (f : ∀ v : FinPlace ℚ, LocalPair A v t → ℝ) (hf : ∀ v, Measurable (f v))
    {n : ℕ} (hn : 0 < n) {e M : ℝ}
    (T : Test A) (hT : hInfinity T ≤ n * M)
    (h : ∀ v : FinPlace ℚ, ∀ᵐ q ∂(induced ρ ht v : Measure (LocalPair A v t)),
      0 ≤ f v q ∧ f v q ≤ gap G T q / n + 2 * e)
    (s : Finset (FinPlace ℚ)) :
    (∑ v ∈ s, ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair A v t))) ≤
      t * M + (s.card : ℝ) * (2 * e) := by
  apply (Finset.sum_le_sum (s := s)
    (fun v _ => (loss_at_prime hb ht T v (f v) (hf v) (h v)).2.2)).trans
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
  refine add_le_add_left ?_ _
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
  obtain ⟨_,hs,hbnd⟩ := hb T t ht
  refine (hs.sum_le_tsum s (fun v _ => expected_nn hi hd T ht v)).trans (hbnd.trans ?_)
  exact (mul_le_mul_of_nonneg_left hT ht.le).trans_eq (by ring)

/-- Summation argument for the unit-circle consequence of Prices 2.11.
The same coefficient test must work at every prime for each power n,
but the exceptional set under each law may depend on the prime and n. -/
theorem sum_loss (hi : ImageLaws ρ) (hd : Laws.Dominates G ρ) (hb : Budget G ρ)
    (ht : 0 < t) (f : ∀ v : FinPlace ℚ, LocalPair A v t → ℝ)
    (hf : ∀ v, Measurable (f v))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) {M : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∃ T : Test A, hInfinity T ≤ n * (M + 2 * ε n) ∧
      ∀ v : FinPlace ℚ, ∀ᵐ q ∂(induced ρ ht v : Measure (LocalPair A v t)),
        0 ≤ f v q ∧ f v q ≤ gap G T q / n + 2 * ε n) :
    (∀ v, Integrable (f v) (induced ρ ht v : Measure (LocalPair A v t))) ∧
    Summable (fun v => ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair A v t))) ∧
    (∑' v, ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair A v t))) ≤ t * M := by
  obtain ⟨U,_,hu⟩ := h 1 one_pos
  have h1 (v : FinPlace ℚ) := loss_at_prime hb ht U v (f v) (hf v) (hu v)
  let g (v : FinPlace ℚ) := ∫ q, f v q ∂(induced ρ ht v : Measure (LocalPair A v t))
  have hg : 0 ≤ g := fun v => (h1 v).2.1
  have bound (s : Finset (FinPlace ℚ)) : ∑ v ∈ s, g v ≤ t * M := by
    have hlim : Tendsto (fun n => t * (M + 2 * ε n) + (s.card : ℝ) * (2 * ε n))
        atTop (𝓝 (t * M)) := by
      simpa only [mul_zero, add_zero] using
        ((((he.const_mul 2).const_add M).const_mul t).add
          ((he.const_mul 2).const_mul (s.card : ℝ)))
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨T,hT,hv⟩ := h n hn
    exact finite_sum_loss hi hd hb ht f hf hn T hT hv s
  exact ⟨fun v => (h1 v).1, summable_of_sum_le hg bound, Real.tsum_le_of_sum_le hg bound⟩

end
end Erdos366.Prices.Torus
