import CT11Apply
namespace Erdos366.MarkerFee
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open scoped Classical BigOperators
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Transcendence.Tensor
open Module Erdos366.FixedTaps WindowPrice
open Erdos366.BillIdentity Erdos366.PacketFamily
open Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.LeafScale
open Erdos366.ShadowGate Erdos366.RestoreGate Erdos366.SplitDigits
open Erdos366.ReturnGate Erdos366.LinearGate
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
    {A : Env X} {H : ℝ}

theorem half_log {x : ℝ} (hx : 0 < x) (hH : 0 ≤ H)
    (h : x ≤ 3 + Real.exp (2*H)) :
    Real.log x / 2 ≤ H + Real.log 2 := by
  have one : 1 ≤ Real.exp (2*H) := Real.one_le_exp_iff.mpr (by positivity)
  have bound : x ≤ Real.exp (2 * (H + Real.log 2)) := by
    rw [mul_add,Real.exp_add, two_mul (Real.log _),Real.exp_add,
        Real.exp_log (by norm_num : (0:ℝ) < 2)]
    linarith
  have q := Real.log_le_log hx bound
  rw [Real.log_exp] at q
  linarith

/-- The marker multiplier has denominator one and zero shift. No
count of the points in the assignment or in its fibres appears. -/
theorem rms_bound (m : Mark E A) (hH : 0 ≤ H)
    (h : ∀ (σ : E →+* ℂ) x, ‖σ (m.f x)‖ ≤ Real.exp H) :
    (Win.marker m.I m.f m.h).rms ≤ H + Real.log 2 := by
  let _ := Fintype.ofFinite X
  let f := fun (σ : E →+* ℂ) x => ‖σ (m.f x)‖ ^ 2
  have upper : (𝔼 σ, 𝔼 x, f σ x) ≤ Real.exp (2*H) := by
    refine Finset.expect_le Finset.univ_nonempty fun σ _ =>
      Finset.expect_le Finset.univ_nonempty fun x _ => ?_
    rw [two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (h σ x) 2
  have lower : 0 ≤ (𝔼 σ, 𝔼 x, f σ x) := by
    exact Finset.expect_nonneg fun σ _ => Finset.expect_nonneg fun x _ => sq_nonneg _
  have base (b : Prop) [Decidable b] :
      0 < (if b then (1:ℝ) else 3) ∧ (if b then (1:ℝ) else 3) ≤ 3 := by
    by_cases hb : b <;> norm_num [hb]
  unfold Win.rms
  simp only [Win.marker,mul_zero,Real.exp_zero,one_mul,
    show ((1:𝓞 E):E) = 1 from rfl,div_one]
  apply half_log _ hH
  · exact add_le_add (base _).2 upper
  · exact add_pos_of_pos_of_nonneg (base _).1 lower

end
end Erdos366.MarkerFee
