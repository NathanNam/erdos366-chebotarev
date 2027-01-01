import H57Estimate
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]
open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator

open Filter

theorem small_remainder (m : ℕ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ b : ℕ in atTop, 2 ≤ b ∧ (m : ℝ) * (1 + 2 * Real.log b) ≤ b * u := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((4*m/u)^2)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with b h h2
  have hp : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hr := Real.sqrt_pos_of_pos hp
  have hr' := Real.sq_sqrt hp.le
  have h1 : 4*m ≤ Real.sqrt b * u := by
    apply (div_le_iff₀ hu).mp
    exact (Real.le_sqrt (by positivity) hp.le).mpr
      (hN.le.trans (by exact_mod_cast h))
  have hl : 1 + 2 * Real.log b ≤ 4 * Real.sqrt b := by
    conv_lhs => rw [← hr',Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hr]
  refine ⟨h2,(mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans ?_⟩
  calc
    _ = 4 * m * Real.sqrt b := by ring
    _ ≤ Real.sqrt b * u * Real.sqrt b := mul_le_mul_of_nonneg_right h1 hr.le
    _ = b*u := by rw [mul_right_comm,← sq,hr']

theorem frob_mul {α : Type} [Fintype α] (a : α → ℂ) (v : ℂ) :
    frobenius (fun i => v * a i) = ‖v‖ * frobenius a := by
  simp only [frobenius,norm_mul,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem frob_pos {α : Type} [Fintype α] {a : α → ℂ} (ha : ∃ i, a i ≠ 0) :
    0 < frobenius a := by
  obtain ⟨i,h⟩ := ha
  exact Real.sqrt_pos_of_pos (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr h)⟩)

variable (c : ℝ) (b : ℕ) (y : n → ℂ) (Z : Matrix n n ℂ)

def cost (v : ℂ) := Real.log (frobenius (fun i => v ^ b * array c b y Z i))

theorem cost_bound (hb : 2 ≤ b) (hs : Z.IsSymm) (hn : ‖secondScale c Z‖ < 1)
    (v : ℂ) (hv : v ≠ 0) {q δ : ℝ}
    (hQ : Q (secondScale c Z) (firstScale c y) / 2 ≤ q / 2 + δ)
    (hδ : (Fintype.card n : ℝ) * (1 + 2 * Real.log b) ≤ b * δ) :
    cost c b y Z v ≤ b * (q / 2 + Real.log ‖v‖ + 2 * δ) := by
  rw [cost, frob_mul, Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero _ hv))
    (frob_pos (array_nonzero c b y Z hb)).ne', norm_pow, Real.log_pow]
  linarith only [hermite_norm c b y Z hb hs hn, hδ,
    mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg b)]

end
end Erdos366.Hermite
