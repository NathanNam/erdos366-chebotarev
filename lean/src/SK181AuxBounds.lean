import SK181AuxTag
import SK176Tau

/- Signed window prices. Adapted from skel176/SK176Tau.lean with arbitrary signs.
   All calculations use the original tests and laboratories. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 7600
noncomputable section
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
open WindowPrice
open scoped BigOperators
variable {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Env Ω}

def retag181 (w : Win E A) (V : ℝ) : Win E A :=
  { w with tau := Real.exp (-V), nonneg := (Real.exp_pos _).le }

omit [IsGalois ℚ E] in
theorem rmsRetag181 (w : Win E A) (V : ℝ)
    (he : ∀ (φ : E →+* ℂ) (u : Ω), ‖φ ((w.x u : E) / w.d)‖ ≤ Real.exp V) :
    (retag181 w V).rms181 ≤ Real.log 2 := by
  let := Fintype.ofFinite Ω
  let M := (𝔼 φ : E →+* ℂ, 𝔼 u : Ω, ‖φ ((w.x u : E) / w.d)‖ ^ 2)
  have hm : M ≤ Real.exp V ^ 2 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro φ _
    apply Finset.expect_le Finset.univ_nonempty
    intro u _
    exact pow_le_pow_left₀ (norm_nonneg _) (he φ u) 2
  have hm0 : 0 ≤ M := by
    apply Finset.expect_nonneg
    intro φ _
    exact Finset.expect_nonneg fun _ _ => sq_nonneg _
  have h1 : Real.exp (2 * -V) * M ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
    rw [sq, ← Real.exp_add, ← Real.exp_add, show 2 * -V + (V + V) = 0 by ring,Real.exp_zero]
  let c : ℝ := if w.cut.J = w.cut.I then 1 else 3
  have hc : 0 < c ∧ c ≤ 3 := by unfold c; split <;> norm_num
  unfold Win.rms181
  simp only [retag181, Win.shift181, Real.log_exp]
  change Real.log (c + Real.exp (2 * -V) * M) / 2 ≤ Real.log 2
  have hp := hc.1
  have hl := Real.log_le_log (show 0 < c + Real.exp (2 * -V) * M by positivity)
    (show c + Real.exp (2 * -V) * M ≤ 2 * 2 by linarith [hc.2])
  rw [Real.log_mul (by norm_num) (by norm_num)] at hl
  linarith

omit [IsGalois ℚ E] in
omit [NumberField E] [Finite Ω] [Nonempty Ω] in
theorem discountRetag181 (w : Win E A) (V H κ : ℝ) (I : Band) (hk : 0 < κ) :
    (Test.win (retag181 w V) I H).discount181 κ =
    Test.win (retag181 w V) I (H + max (κ * V / I.lo) (κ * V / I.hi)) := by
  rw [Test.win, Test.discount_run181, Cmd.discount181]
  congr 1
  simp only [retag181, Win.shift181, Real.log_exp]
  rw [mul_min_of_nonneg _ _ hk.le, ← mul_div_assoc, ← mul_div_assoc, mul_neg,
    neg_div, neg_div]
  rcases le_total (κ * V / I.lo) (κ * V / I.hi) with h | h
  · rw [min_eq_left (neg_le_neg h), max_eq_right h, sub_neg_eq_add]
  · rw [min_eq_right (neg_le_neg h), max_eq_left h, sub_neg_eq_add]

omit [IsGalois ℚ E] in
theorem feeRetag181 (w : Win E A) (V H κ : ℝ) (I : Band) (hk : 0 < κ)
    (he : ∀ (φ : E →+* ℂ) (u : Ω), ‖φ ((w.x u : E) / w.d)‖ ≤ Real.exp V) :
    κ * (Test.win (retag181 w V) I H).fee181 ≤ κ * w.cut.I.mass * Real.log 5 / I.lo := by
  have hl := I.pos
  have hi := hl.trans I.lt
  have hb := modeRBound176 (div_pos hl hi) ((div_lt_one hi).mpr I.lt)
  rw [Test.win, Test.fee_run181, Cmd.fee181]
  have h₀ := rmsRetag181 w V he
  have h₁ : 0 < w.cut.I.mass := w.cut.I.mass_pos
  have h₂ := I.width_pos
  calc
    _ ≤ κ * (w.cut.I.mass * I.width * (psi (I.lo / I.hi) + Real.log 2)) := by
      change κ * (w.cut.I.mass * I.width * _) ≤ _
      gcongr
    _ = κ * w.cut.I.mass * ((1-I.lo/I.hi) * (psi (I.lo / I.hi) + Real.log 2)) / I.lo := by
      unfold Band.width
      field_simp
    _ ≤ _ := by gcongr


omit [IsGalois ℚ E] [NumberField E] [Finite Ω] [Nonempty Ω] in
theorem pureDiscount181 {t : Test E A} (ht : t.Pure) (κ : ℝ) :
    t.discount181 κ = t := by
  induction t using Test.induct2 <;> simp_all [Win.shift181]

omit [IsGalois ℚ E] [Nonempty Ω] in
theorem pureFee181 {t : Test E A} (ht : t.Pure) : t.fee181 = t.fee := by
  induction t using Test.induct2 <;> simp_all [Win.rms181,Win.shift181,Win.rms]

end Erdos366.Skeleton.Neutral
end

#print axioms Erdos366.Skeleton.Neutral.retag181
#print axioms Erdos366.Skeleton.Neutral.rmsRetag181
#print axioms Erdos366.Skeleton.Neutral.discountRetag181
#print axioms Erdos366.Skeleton.Neutral.feeRetag181
#print axioms Erdos366.Skeleton.Neutral.pureDiscount181
#print axioms Erdos366.Skeleton.Neutral.pureFee181
