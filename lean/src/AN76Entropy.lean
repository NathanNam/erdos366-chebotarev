import AN76Law

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
variable {X Y : Type} [Fintype X] (f : X → Y)

/-- Empirical distribution under the uniform assignment law of Prices, 2221–2228. -/
def mass (y : Y) : ℝ := (#{x | f x = y} : ℝ) / Fintype.card X

def entropy : ℝ :=
  ∑ y ∈ univ.image f, -(mass f y) * Real.log (mass f y)

theorem expectation (c : Y → ℝ) :
    mean (fun x => c (f x)) = ∑ y ∈ univ.image f, mass f y * c y := by
  have eq := sum_fiberwise_of_maps_to (s := univ) (t := univ.image f) (g := f)
    (fun i hi => mem_image_of_mem f hi) (fun i => c (f i))
  unfold mean
  rw [← eq, sum_div]
  refine sum_congr rfl fun y _ => ?_
  have h : ∑ i ∈ univ with f i = y, c (f i) =
      ∑ _i ∈ univ with f _i = y, c y := by
    exact sum_congr rfl (fun i hi => congrArg c (mem_filter.mp hi).2)
  rw [h,sum_const,nsmul_eq_mul,mass]
  ring

theorem mass_nonneg (y : Y) : 0 ≤ mass f y := by unfold mass; positivity

variable [Nonempty X]

theorem total : ∑ y ∈ univ.image f, mass f y = 1 := by
  have z : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simpa only [mean,sum_const,card_univ,nsmul_eq_mul,mul_one,div_self z] using
    (expectation f (fun _ => 1)).symm

theorem mass_pos (y : Y) (hy : y ∈ univ.image f) : 0 < mass f y := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩))
    (Nat.cast_pos.mpr Fintype.card_pos)

theorem cross (p z : ℝ) (hp : 0 < p) :
    -p * Real.log p ≤ p*z + (Real.exp (-z) - p) := by
  have a := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-z)) hp)
  rw [Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp] at a
  have b := mul_le_mul_of_nonneg_left a hp.le
  rw [mul_sub _ (_ / _),mul_div_cancel₀ _ hp.ne'] at b
  linarith

/-- Entropy is bounded by the mean length of any code on the range. -/
theorem entropy_le (c : Y → ℝ)
    (hc : ∑ y ∈ univ.image f, Real.exp (-c y) ≤ 1) :
    entropy f ≤ mean (fun x => c (f x)) := by
  rw [expectation]
  have h := sum_le_sum (s := univ.image f) (fun y hy => cross (mass f y) (c y) (mass_pos f y hy))
  rw [sum_add_distrib,sum_sub_distrib,total] at h
  exact h.trans (add_le_of_nonpos_right (sub_nonpos.mpr hc))

end
end Erdos366.Carry
