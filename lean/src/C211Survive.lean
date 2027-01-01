import C211Rule
import C211Spec
import C211Norm

namespace Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus

variable {K A X ν I : Type} [Field K] [Field A]
variable {G : Functional circleWidth (trivAV A)} {L : Layout Plane X}
variable {H : Family ν A} {J : Family (Option ν) A}
variable {n D : ℕ} {d : ν →₀ ℕ} {w : ν → ℝ} {s : Finset Plane}
variable {t C δ M : ℝ} {c : I → ℝ} {u : I → Option ν → ℝ}

variable [Fintype X] [Fintype I]
variable {S : X → MvPolynomial (Option ν) K}

theorem surviving_term (σ : K →+* ℂ) (m : I → ℝ)
    (ht : 0 < t) (hn : 0 < n) (hm : ∀ j, 0 ≤ m j)
    (hf : ∀ z : Option ν → ℂ,
      (∀ a, ‖z a‖ = Real.exp ((t⁻¹ • ∑ j, m j • u j) a)) →
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ σ z (S x)‖ ^ 2) ≤ Real.exp M)
    {b : ℕ} (hb : keep d n C δ c u b) :
    (∑ x, ‖σ (coeff (tpow S n) (extend d b) x)‖ ^ 2) ≤
      Real.exp (2 * (n * (M + ∑ j, (m j / t) * (c j - C + δ)))) := by
  have h := frob_power_shifted S σ (t⁻¹ • ∑ j, m j • u j) (M := M)
    (fun z hz => square_exp (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hf z hz)) n (extend d b)
  apply h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left _ zero_le_two))
  have he : t⁻¹ • ∑ j, m j • u j = ∑ j, (m j / t) • u j := by
    simp only [Finset.smul_sum,smul_smul,div_eq_inv_mul]
  rw [he, map_sum]
  simp only [map_smul,smul_eq_mul]
  exact mass_bound m c (fun j => wt (extend d b) (u j)) ht hn hm hb

/-- The correction is a tensor over K even if S has denominators. -/
def correction (S : X → MvPolynomial (Option ν) K) (n : ℕ) (d : ν →₀ ℕ)
    (B : Finset ℕ) : (Fin n → X) → K :=
  ∑ b ∈ B, coeff (tpow S n) (extend d b)

theorem surviving_sum (σ : K →+* ℂ) (m : I → ℝ)
    (ht : 0 < t) (hn : 0 < n) (hm : ∀ j, 0 ≤ m j)
    (hf : ∀ z : Option ν → ℂ,
      (∀ a, ‖z a‖ = Real.exp ((t⁻¹ • ∑ j, m j • u j) a)) →
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ σ z (S x)‖ ^ 2) ≤ Real.exp M)
    (hD : ∀ x, (S x).totalDegree ≤ D) (d : ν →₀ ℕ) (c : I → ℝ) (C δ : ℝ) :
    let V := coeff (tpow (atOne S) n) d
    let R := correction S n d (removed d n D C δ c u)
    Real.sqrt (∑ x, ‖σ ((V - R) x)‖ ^ 2) ≤
      ((n * D + 1 : ℕ) : ℝ) * Real.exp (n * (M + ∑ j, (m j / t) * (c j - C + δ))) := by
  let B := Finset.range (n*D+1)
  let Y := fun b => coeff (tpow S n) (extend d b)
  let J := B.filter (keep d n C δ c u)
  have eq : coeff (tpow (atOne S) n) d - correction S n d (removed d n D C δ c u) =
      ∑ b ∈ J, Y b := by
    rw [sub_eq_iff_eq_add,split_coeff S hD n d]
    exact (Finset.sum_filter_add_sum_filter_not B (keep d n C δ c u) Y).symm
  dsimp only
  rw [eq]
  have hj : J.card ≤ n * D + 1 :=
    (Finset.card_le_card (Finset.filter_subset _ B)).trans_eq (Finset.card_range _)
  exact (norm_sum σ J Y _ (fun b hb =>
    surviving_term σ m ht hn hm hf (Finset.mem_filter.mp hb).2)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (Real.exp_pos _).le)


end
end Erdos366.Prices.Cut
