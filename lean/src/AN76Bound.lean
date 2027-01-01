import AN76Code
import AN76Size
import AN76Taps

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false
open Finset

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
  {Y S : ℝ} {r : ℕ} (x : X → ι → ℤ)

theorem rare (hS : Real.log 2 ≤ S) (hm : Real.exp (Y+S) ≤ (modulus r : ℝ))
    (hx : ∀ a j, ((x a j).natAbs : ℝ) ≤ Real.exp Y) (j : ι) :
    mean (fun w => if vector r x w j ≠ 0 then 1 else 0) ≤ Real.exp (-S) := by
  rw [probability x j (fun a => (fits hS hm _ (hx a j)).1)]
  exact mean_le _ (fun a => (fits hS hm _ (hx a j)).2)

theorem unit_charge (hS : Real.log 2 ≤ S) (hm : Real.exp (Y+S) ≤ (modulus r : ℝ))
    (hx : ∀ a j, ((x a j).natAbs : ℝ) ≤ Real.exp Y) (j : ι) :
    mean (fun w => length S (vector r x w j)) ≤ (1+S+Real.log 2)*Real.exp (-S) := by
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have ha : 0 ≤ S + Real.log 2 := add_nonneg (h2.trans hS) h2
  let f (w : X × Fresh ι r) : ℝ := if vector r x w j ≠ 0 then 1 else 0
  have hc : (Fintype.card (X × Fresh ι r) : ℝ) ≠ 0 := by positivity
  calc
    _ = Real.exp (-S) + (S+Real.log 2)*mean f := by
      simp only [mean,length,f,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
      field_simp
    _ ≤ Real.exp (-S) + (S+Real.log 2)*Real.exp (-S) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (rare x hS hm hx j) ha)
    _ = _ := by ring

theorem mean_charge (hS : Real.log 2 ≤ S) (hm : Real.exp (Y+S) ≤ (modulus r : ℝ))
    (hx : ∀ a j, ((x a j).natAbs : ℝ) ≤ Real.exp Y) :
    mean (fun w => code S (vector r x w)) ≤
      (Fintype.card ι : ℝ) * ((1+S+Real.log 2)*Real.exp (-S)) := by
  have h := sum_le_sum (s := univ) (fun j _ => unit_charge x hS hm hx j)
  simp only [mean,sum_const,card_univ,nsmul_eq_mul,← sum_div] at h
  unfold mean code
  rw [sum_comm]
  exact h

/-- Spectral 9236–9239 for the joint carry, via a product code. -/
theorem carry_entropy (hS : Real.log 2 ≤ S) (hm : Real.exp (Y+S) ≤ (modulus r : ℝ))
    (hx : ∀ a j, ((x a j).natAbs : ℝ) ≤ Real.exp Y) :
    entropy (vector r x) ≤ (Fintype.card ι : ℝ) * ((1+S+Real.log 2)*Real.exp (-S)) := by
  have h a i := (fits hS hm _ (hx a i)).1
  exact (entropy_le _ (code S) (kraft S r x h _ (by simp))).trans (mean_charge x hS hm hx)

end
end Erdos366.Carry
