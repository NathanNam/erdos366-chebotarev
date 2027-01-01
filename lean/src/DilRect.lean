import Mathlib.Analysis.Complex.CauchyIntegral

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Filter MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem rect_shift_eq {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ F z) (T : ℝ) :
    (∫ t in -T..T, F ((b:ℂ)+(t:ℂ)*Complex.I)) -
    (∫ t in -T..T, F ((a:ℂ)+(t:ℂ)*Complex.I)) =
    ((∫ x in a..b, F ((x:ℂ)+(T:ℂ)*Complex.I)) -
      (∫ x in a..b, F ((x:ℂ)+((-T:ℝ):ℂ)*Complex.I))) / Complex.I := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a,-T⟩ ⟨b,T⟩
    (fun z hz => by
      have hx : z.re ∈ Set.uIcc a b := hz.1
      rw [Set.uIcc_of_le hab] at hx
      exact (hd z hx.1 hx.2).differentiableWithinAt)
  rw [eq_div_iff Complex.I_ne_zero]
  simp only [smul_eq_mul] at h
  linear_combination h

theorem rect_shift {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ F z)
    (ht : Tendsto (fun T : ℝ => ∫ x in a..b, F ((x:ℂ)+(T:ℂ)*Complex.I)) atTop (𝓝 0))
    (hb : Tendsto (fun T : ℝ => ∫ x in a..b, F ((x:ℂ)+(T:ℂ)*Complex.I)) atBot (𝓝 0)) :
    Tendsto (fun T : ℝ => (∫ t in -T..T, F ((b:ℂ)+(t:ℂ)*Complex.I)) -
      (∫ t in -T..T, F ((a:ℂ)+(t:ℂ)*Complex.I))) atTop (𝓝 0) := by
  have h := (ht.sub (hb.comp tendsto_neg_atTop_atBot)).div_const Complex.I
  rw [sub_zero,zero_div] at h
  exact h.congr' (Eventually.of_forall (fun T => (rect_shift_eq hab hd T).symm))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms rect_shift_eq
#print axioms rect_shift
