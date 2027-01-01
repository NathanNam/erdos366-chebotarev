import PrimeScale
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

namespace Erdos366.MomentTail
open Finset Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- A pointwise telescoping majorant suffices for an arbitrary finite set of indices. -/
theorem subseries (f g : ℕ → ℝ) (hpos : ∀ n, 0 ≤ f n)
    (hg : ∀ n, 0 ≤ g (n+2))
    (h : ∀ n, g (n+2) ≤ f (n+1) - f (n+2))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, g p ≤ f 1 := by
  have full (n : ℕ) : ∑ p ∈ Icc 2 (n+1), g p ≤ f 1 - f (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 2 ≤ n+1+1),
          Finset.sum_insert (by simp)]
      change g (n+2) + ∑ p ∈ Icc 2 (n+1), g p ≤ f 1 - f (n+2)
      linarith only [ih,h n]
  let m := S.sup id
  have sub : S ⊆ Icc 2 (m+1) := by
    intro p hp
    have le : p ≤ m := le_sup (f := id) hp
    exact mem_Icc.mpr ⟨hS p hp,by omega⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) ((full m).trans (sub_le_self _ (hpos _)))
  intro p hp _
  have ge := (mem_Icc.mp hp).1
  simpa only [Nat.sub_add_cancel ge] using hg (p-2)

/-- Bound one logarithmic summand using a difference of inverse square roots. -/
theorem log_step (x : ℝ) (hx : 0 < x) :
    log (x+1) / (x+1)^2 ≤ 4 / √x - 4 / √(x+1) := by
  have h₁ : 0 < x+1 := by linarith
  have hlog := log_le_sub_one_of_pos (Real.sqrt_pos_of_pos h₁)
  rw [Real.log_sqrt h₁.le] at hlog
  calc
    _ ≤ 2 * √(x+1) / (x+1)^2 := by
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 2 / (√(x+1))^3 := by
      have hp := Real.sqrt_pos_of_pos h₁
      field_simp
      nlinarith [congrArg (fun z : ℝ => z^2) (Real.sq_sqrt h₁.le)]
    _ ≤ _ := by
      let a := √(x+1)
      let b := √x
      have ha : 0 < a := Real.sqrt_pos_of_pos h₁
      have hb : 0 < b := Real.sqrt_pos_of_pos hx
      have hle : b ≤ a := Real.sqrt_le_sqrt (by linarith : x ≤ x+1)
      have hsq : (a-b)*(a+b) = 1 := by
        have sa : a^2 = x+1 := Real.sq_sqrt h₁.le
        have sb : b^2 = x := Real.sq_sqrt hx.le
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hle ha.le
      have hmaj : b*(a+b) ≤ 2*a^2 := by nlinarith
      have hprod := mul_le_mul_of_nonneg_left hmaj (sub_nonneg.mpr hle)
      rw [mul_left_comm,hsq,mul_one] at hprod
      change 2 / a ^ 3 ≤ 4 / b - 4 / a
      field_simp
      nlinarith only [hprod]

theorem bounded_series : ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) →
    ∑ p ∈ S, Real.log (p:ℝ) / (p:ℝ)^2 ≤ K := by
  refine ⟨4,by norm_num,fun S hS => ?_⟩
  let f := fun p : ℕ => 4 / √(p:ℝ)
  have hf : f 1 = 4 := by simp [f]
  rw [← hf]
  refine subseries f (fun p => log (p:ℝ) / (p:ℝ)^2) (fun n => by unfold f; positivity)
    (fun n => div_nonneg (log_nonneg (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]))
      (sq_nonneg _)) (fun n => ?_) S hS
  rw [show n+2=n+1+1 by omega]
  simpa only [f,Nat.cast_add,Nat.cast_one] using
    log_step (↑(n+1:ℕ)) (by positivity)

theorem geometric (p : ℕ) (hp : 2 ≤ p) (m : ℕ) :
    (∑ j ∈ Finset.Icc 2 m, 1 / (p:ℝ)^j) ≤ 2 / (p:ℝ)^2 := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have hp' : 0 < (p:ℝ) := by linarith
  refine subseries (fun n => 2 / (p:ℝ)^(n+1)) (fun n => 1 / (p:ℝ)^n)
    (fun _ => by positivity) (fun _ => by positivity) (fun n => ?_) _ (fun _ hj => (mem_Icc.mp hj).1)
  rw [pow_succ _ (n+2)]
  field_simp
  linarith

end
end Erdos366.MomentTail

#print axioms Erdos366.MomentTail.subseries
#print axioms Erdos366.MomentTail.log_step
#print axioms Erdos366.MomentTail.bounded_series
#print axioms Erdos366.MomentTail.geometric
