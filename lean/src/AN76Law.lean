import AN76Lift

namespace Erdos366.Carry
noncomputable section
set_option autoImplicit false
open Finset

variable {X Y ι : Type} [Fintype X] [Fintype Y]

/-- Uniform on assignments. No body weight enters the average. -/
def mean (f : X → ℝ) := (∑ x, f x) / (Fintype.card X : ℝ)

theorem reindex (e : X ≃ Y) (f : Y → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  unfold mean
  rw [e.sum_comp f,Fintype.card_congr e]

theorem first [Nonempty Y] (f : X → ℝ) :
    mean (fun a : X × Y => f a.1) = mean f := by
  have h : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [mul_comm _ (↑(Fintype.card Y):ℝ),mul_div_mul_left _ _ h]

theorem product_mean (f : X × Y → ℝ) :
    mean f = mean (fun x => mean (fun y => f (x,y))) := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  ring

theorem mean_le [Nonempty X] (f : X → ℝ) {b : ℝ} (h : ∀ x, f x ≤ b) : mean f ≤ b := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card X)).mpr
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm b] using
    (sum_le_sum (s := univ) (fun i _ => h i))

variable [Fintype ι] [DecidableEq ι]
theorem coordinate [Nonempty Y] (j : ι) (f : Y → ℝ) :
    mean (fun y : ι → Y => f (y j)) = mean f := by
  let e := Equiv.piSplitAt j (fun _ => Y)
  exact (reindex e (fun a => f a.1)).trans (first f)

end
end Erdos366.Carry
