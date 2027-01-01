import SK160End
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- One dyadic interval costs at most twice Chebyshev's constant, independently
of the position of the interval. No estimate in a short interval is needed. -/
theorem prime_log_shell (A : Finset Nat.Primes) (y : ℝ) (hy : 0 < y)
    (h : ∀ p ∈ A, y / 2 ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ y) :
    (∑ p ∈ A, Real.log p.val / (p.val : ℝ)) ≤ 6 := by
  have ht : (∑ p ∈ A, Real.log p.val) ≤ Chebyshev.theta y := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    have hi : Set.InjOn (fun p : Nat.Primes => p.val) (↑A : Set Nat.Primes) :=
      fun _ _ _ _ he => Subtype.ext he
    have he := Finset.sum_image (f := fun a : ℕ => Real.log a) hi
    rw [← he]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (h p hp).2, p.property⟩
    · intro a ha _
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE ha).one_le)
  calc
    _ ≤ ∑ p ∈ A, Real.log p.val / (y / 2) := by
      refine Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_left ?_ (by positivity) (h p hp).1
      exact Real.log_nonneg (by exact_mod_cast p.property.one_le)
    _ = (∑ p ∈ A, Real.log p.val) / (y / 2) := (Finset.sum_div _ _ _).symm
    _ ≤ 6 := by
      apply (div_le_iff₀ (by positivity : 0 < y / 2)).mpr
      have h4 : Real.log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      apply (ht.trans (Chebyshev.theta_le_log4_mul_x hy.le)).trans
      linarith [mul_le_mul_of_nonneg_right h4 hy.le]

/-- A logarithmic-width estimate uniform in both endpoints. In particular the
upper endpoint need not have a size bound in terms of the stage parameter. -/
theorem prime_log_range (A : Finset Nat.Primes) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (h : ∀ p ∈ A, x ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ y) :
    (∑ p ∈ A, Real.log p.val / (p.val : ℝ)) ≤ 100 * (1 + (Real.log y - Real.log x)) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (y / x) (by norm_num : (1 : ℝ) < 2)
  replace hm := (div_lt_iff₀ hx).mp hm
  induction m generalizing A y with
  | zero => simp only [pow_zero, one_mul] at hm; exact False.elim (hm.not_ge hxy)
  | succ m ih =>
    have hy := hx.trans_le hxy
    by_cases hsmall : y ≤ 2 * x
    · apply (prime_log_shell A y hy fun p hp => ⟨by linarith [(h p hp).1], (h p hp).2⟩).trans
      linarith [Real.log_le_log hx hxy]
    rw [pow_succ] at hm
    have hhalf : y / 2 < 2 ^ m * x := by linarith
    rw [← Finset.sum_filter_add_sum_filter_not A (fun p => (p.val : ℝ) ≤ y / 2)]
    have hlo := ih (A.filter fun p => (p.val : ℝ) ≤ y / 2) (y / 2) (by linarith)
      (fun p hp => ⟨(h p (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩) hhalf
    have hhi := prime_log_shell (A.filter fun p => ¬ (p.val : ℝ) ≤ y / 2) y hy
      fun p hp => ⟨le_of_not_ge (Finset.mem_filter.mp hp).2, (h p (Finset.mem_filter.mp hp).1).2⟩
    apply (add_le_add hlo hhi).trans
    rw [Real.log_div hy.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    linarith [Real.log_two_gt_d9]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prime_log_shell
#print axioms Erdos366.Skeleton.Neutral.prime_log_range
