import SK250End
import H57Estimate

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Real Erdos366.Hermite

/-- A separate cutoff N fixes the radius loss. At order zero the radius
factor is exactly one even when the chosen radius vanishes. -/
theorem radius251 (C : ℝ) (b N k : ℕ) (hb : 0 < b) (hN : 0 < N) (hk : k < N) :
    exp (-(b : ℝ) * penalty C (k / (b : ℝ))) * (k.factorial : ℝ) *
      exp ((k : ℝ)/2) ≤
      (√(k : ℝ) / (exp C / √(b : ℝ)))^k * (exp 1 * Real.sqrt N) := by
  rcases k.eq_zero_or_pos with h | h
  · subst k
    have hs : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
    simpa [penalty_zero] using one_le_mul_of_one_le_of_one_le
      (one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)) hs
  rw [div_pow, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_right_comm, ← mul_assoc ((√(k : ℝ))^k)]
  refine (penalty_bound_pos C b k hb h).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.sqrt_le_sqrt (by exact_mod_cast hk.le)

theorem product251 {I : Type} [Fintype I] (C : I → ℝ) (b N : ℕ)
    (hb : 0 < b) (hN : 0 < N) (k : I →₀ ℕ) (hk : ∀ i, k i < N) :
    exp (-(b : ℝ) * ∑ i, penalty (C i) (k i / (b : ℝ))) *
      ((∏ i, (k i).factorial : ℕ) : ℝ) * exp ((∑ i, (k i : ℝ))/2) ≤
      (∏ i, (√(k i : ℝ) / (exp (C i) / √(b : ℝ))) ^ k i) *
        (exp 1 * Real.sqrt N) ^ Fintype.card I := by
  have hp := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => by positivity) (fun i _ => radius251 (C i) b N (k i) hb hN (hk i))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ] at hp
  rw [Finset.mul_sum,exp_sum,Nat.cast_prod,
    div_eq_mul_inv (∑ i, (k i : ℝ)) 2,Finset.sum_mul,exp_sum]
  simpa only [div_eq_mul_inv] using hp

/-- The H57 coefficient estimate for independent coordinate weights and
an arbitrary positive truncation. The scale b can equal one. -/
theorem entry251 {I : Type} [Fintype I] (C : I → ℝ) (b N : ℕ)
    (hb : 0 < b) (hN : 0 < N) (k : I →₀ ℕ) (hk : ∀ i, k i < N)
    (q : ℝ) (a : ℂ)
    (ha : ‖a‖ * (∏ i, (√(k i : ℝ) / (exp (C i) / √(b : ℝ))) ^ k i) ≤
      exp (q + (∑ i, (k i : ℝ)) / 2)) :
    ‖(exp (-(b : ℝ) * ∑ i, penalty (C i) (k i / (b : ℝ))) : ℂ) *
      (((∏ i, (k i).factorial : ℕ) : ℂ) * a)‖ ≤
      exp q * (exp 1 * Real.sqrt N) ^ Fintype.card I := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    norm_mul,Complex.norm_natCast]
  let R := ∏ i, (√(k i : ℝ) / (exp (C i) / √(b : ℝ))) ^ k i
  let A := exp (-(b : ℝ) * ∑ i, penalty (C i) (k i / (b : ℝ)))
  let F := ((∏ i, (k i).factorial : ℕ) : ℝ)
  let D := (exp 1 * Real.sqrt N) ^ Fintype.card I
  let t := exp ((∑ i, (k i : ℝ))/2)
  have hr : 0 < R := by
    apply Finset.prod_pos
    intro i _
    rcases (k i).eq_zero_or_pos with h | h
    · rw [h,pow_zero]; exact zero_lt_one
    positivity
  rw [exp_add] at ha
  apply le_of_mul_le_mul_right _ hr
  calc
    A * (F * ‖a‖) * R = (‖a‖ * R) * (A * F) := by ring
    _ ≤ (exp q * t) * (A * F) := mul_le_mul_of_nonneg_right ha
      (mul_nonneg (exp_pos _).le (Nat.cast_nonneg _))
    _ = exp q * (A * F * t) := by ring
    _ ≤ exp q * (R * D) :=
      mul_le_mul_of_nonneg_left (product251 C b N hb hN k hk) (exp_pos _).le
    _ = exp q * D * R := by ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.radius251
#print axioms Erdos366.Skeleton.Neutral.product251
#print axioms Erdos366.Skeleton.Neutral.entry251
