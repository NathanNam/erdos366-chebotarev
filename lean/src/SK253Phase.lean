import SK244End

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


/-- A multiplier on the coupling contributes precisely its real part,
because the unperturbed product is real before taking the projection. -/
theorem cross253 {R y : ℝ} (hR : 0 < R) (u v a w : ℂ) :
    let c := u * v / (R:ℂ)
    (star (w*c) * (u * a / y) * (v * star a / y)).re =
      R * ‖c‖^2 * (‖a‖^2/y^2) * w.re := by
  intro c
  have hc : u * v = (R:ℂ)*c := (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')).symm
  have eq : star c * (u * a / y) * (v * star a / y) =
      ((R * ‖c‖^2 * (‖a‖^2/y^2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_pow,Complex.ofReal_pow,← Complex.conj_mul',← Complex.mul_conj',
      ← Complex.star_def]
    calc
      _ = (u * v) * star c * (a * star a) / (y:ℂ)^2 := by
        simp only [div_eq_mul_inv]
        ring
      _ = _ := by rw [hc]; simp only [div_eq_mul_inv]; ring
  have h : star (w*c) * (u * a / y) * (v * star a / y) =
      (star c * (u * a / y) * (v * star a / y)) * star w := by
    rw [star_mul]
    ring
  rw [h,eq]
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.star_def,Complex.conj_re]

/-- Compensate for the two amplitude multipliers in the coupling. -/
theorem adjust253 {R y : ℝ} (hR : 0 < R) (hy : 0 < y) (u v p : ℂ) :
    (p / ((y^2/R : ℝ):ℂ)) * (((y:ℂ)*u)*((y:ℂ)*v)/(R:ℂ)) = p*u*v := by
  have h₁ := Complex.ofReal_ne_zero.mpr hR.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [Complex.ofReal_div,Complex.ofReal_pow]
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cross253
#print axioms Erdos366.Skeleton.Neutral.adjust253
