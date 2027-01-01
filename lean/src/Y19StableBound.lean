import Y19StableReal

namespace Erdos366.Bands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A constant for a finite family. The common lower frequency bound
is enough. Both the constant and the coefficient can vary by list. -/
theorem uniform_threshold {α : Type} [Finite α] {m : ℕ} (L R : α → ℝ)
    (w : Fin m → ℝ) (l : ℝ) (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 ≤ v → ∀ H : ℝ, C*(1+v) < H →
      0 < H ∧ ∀ (i : α) (u : ℝ), l ≤ u →
        L i + v * R i < u*H ∧ ∀ j, L i + v * R i + u * w j < u * H := by
  let _ := Fintype.ofFinite α
  let M := ‖L‖ + ‖R‖
  let C := 1 + ‖w‖ + M/l
  have hm : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro v hv H hH
  refine ⟨lt_trans (by positivity) hH,?_⟩
  intro i u hu
  have hp := hl.trans_le hu
  have hL : L i ≤ M := by
    have h := norm_le_pi_norm L i
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_add_of_nonneg_right (norm_nonneg _)))
  have hR : R i ≤ M := by
    have h := norm_le_pi_norm R i
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_add_of_nonneg_left (norm_nonneg _)))
  have hB : L i + v * R i ≤ M*(1+v) := by
    rw [mul_add,mul_one,mul_comm M v]
    exact add_le_add hL (mul_le_mul_of_nonneg_left hR hv)
  have htop : ‖w‖ + M*(1+v)/l < H := by
    have haux : M*(1+v)/l = (M/l)*(1+v) := by ring
    rw [haux]
    unfold C at hH
    linarith only [hH,hv,mul_nonneg (norm_nonneg w) hv]
  have hgap : M*(1+v) < u*(H-‖w‖) := by
    have h1 : M*(1+v)/l < H-‖w‖ := by linarith only [htop]
    have h2 := (div_lt_iff₀ hl).mp h1
    rw [mul_comm u]
    exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hu
      (lt_of_le_of_lt (by positivity) h1).le)
  rw [mul_sub] at hgap
  have hw : 0 ≤ u * ‖w‖ := mul_nonneg hp.le (norm_nonneg _)
  refine ⟨by linarith only [hgap,hB,hw],?_⟩
  intro j
  have hj := norm_le_pi_norm w j
  rw [Real.norm_eq_abs] at hj
  have hju := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hj) hp.le
  linarith only [hju,hB,hgap]

end
end Erdos366.Bands
