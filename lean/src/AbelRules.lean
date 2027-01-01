import AbelBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem LogMean.congr (h : LogMean f a) (he : ∀ x : ℝ, 1 ≤ x → f x = g x) :
    LogMean g a := by
  have hp (x : ℝ) (hx : 1 ≤ x) : Set.EqOn f g (Set.uIcc 1 x) := by
    rw [Set.uIcc_of_le hx]
    exact fun y hy => he y hy.1
  refine ⟨fun x hx => (h.int x hx).congr (fun _ ht => hp x hx (Set.uIoc_subset_uIcc ht)),?_⟩
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨C,hC,fun x hx => ?_⟩
  have he' : (∫ t in (1:ℝ)..x, f t - a) = ∫ t in (1:ℝ)..x, g t - a :=
    intervalIntegral.integral_congr (fun _ ht => congrArg (· - a) (hp x hx ht))
  rw [← he']
  exact hb x hx

theorem LogMean.const_add (h : LogMean f a) (b : ℝ) :
    LogMean (fun x => f x + b) (a+b) := by
  refine ⟨fun x hx => (h.int x hx).add intervalIntegrable_const,?_⟩
  simp only [add_sub_add_right_eq_sub]
  exact h.bound

theorem LogMean.mul (h : LogMean f a) (b : ℝ) :
    LogMean (fun x => b*f x) (b*a) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨fun x hx => (h.int x hx).const_mul _,|b| * C,by positivity,fun x hx => ?_⟩
  simp only [← mul_sub,intervalIntegral.integral_const_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)

theorem LogMean.sub (h : LogMean f a) (k : LogMean g b) :
    LogMean (fun x => f x - g x) (a-b) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨D,hD,hd⟩ := k.bound
  refine ⟨fun x hx => (h.int x hx).sub (k.int x hx),C+D,by positivity,fun x hx => ?_⟩
  simp only [show ∀ t, f t - g t - (a-b) = f t - a - (g t - b) from fun t => by ring]
  rw [intervalIntegral.integral_sub ((h.int x hx).sub intervalIntegrable_const)
    ((k.int x hx).sub intervalIntegrable_const), add_mul]
  exact (abs_sub _ _).trans (add_le_add (hb x hx) (hd x hx))

theorem LogMean.add (h : LogMean f a) (k : LogMean g b) :
    LogMean (fun x => f x + g x) (a+b) := by
  simpa using h.sub (k.mul (-1))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms LogMean.congr
#print axioms LogMean.const_add
#print axioms LogMean.mul
#print axioms LogMean.sub
#print axioms LogMean.add
