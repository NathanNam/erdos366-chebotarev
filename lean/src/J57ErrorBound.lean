import J57Base
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix
variable {n : Type}
variable {s s' a t v : n → ℂ} {c H h V δ E : ℝ}

theorem small_add (hs : Small s H) (ht : Small t h) : Small (s + t) (H + h) := by
  intro i
  exact (norm_add_le _ _).trans (add_le_add (hs i) (ht i))

variable [Fintype n]

/-- An entrywise bound on the matrix gives the row-sum estimate for
each output coordinate. -/
theorem small_action {A : Matrix n n ℂ} (hc : 0 ≤ c) (hA : ∀ k i, ‖A k i‖ ≤ c)
    (hs : Small s H) : Small (A *ᵥ s) ((Fintype.card n : ℝ) * c * H) := by
  intro k
  change ‖∑ i, A k i * s i‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i, ‖A k i * s i‖ ≤ ∑ _ : n, c * H := Finset.sum_le_sum fun i _ =>
      (norm_mul_le _ _).trans (mul_le_mul (hA k i) (hs i) (norm_nonneg _) hc)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

variable [DecidableEq n]

theorem small_diagonal (hv : 0 ≤ V) (hV : Small v V) (hs : Small s H) :
    Small (diagonal v *ᵥ s) (V * H) := by
  intro k
  rw [mulVec_diagonal]
  exact (norm_mul_le _ _).trans (mul_le_mul (hV k) (hs k) (norm_nonneg _) hv)

theorem ideal_step {B : Triple n ℂ} (_hh : 0 ≤ H) (hv : 0 ≤ V) (hc : 0 ≤ c)
    (hB : Bound B c) (hV : Small v V) (hs : Small s H) (ha : Small a H) (ht : Small t H) :
    Small (act B v 0 s a t) ((1 + V + 3 * (Fintype.card n : ℝ) * c) * H) := by
  have hA := small_action (A := B.A) hc (fun k i => (hB k i).1) hs
  have hP := small_action (A := B.P) hc (fun k i => (hB k i).2.1) ha
  have hQ := small_action (A := B.Q) hc (fun k i => (hB k i).2.2) ht
  have h0 := small_add ha (small_diagonal hv hV hs)
  rw [act,sub_zero,one_smul]
  convert small_add h0 (small_add (small_add hA hP) hQ) using 1
  ring
end
end Erdos366.Chain

