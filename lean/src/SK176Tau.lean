import SK175Law
import SK176Entropy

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

open WindowPrice
open scoped BigOperators
variable {Ω : Type} [Finite Ω] [Nonempty Ω] {A : Env Ω}

def retag176 (w : Win E A) (V : ℝ) : Win E A :=
  { w with tau := max (-V) 0, nonneg := le_max_right _ _ }

omit [IsGalois ℚ E] in
theorem rmsRetag176 (w : Win E A) (V : ℝ) (hv : V ≤ 0)
    (he : ∀ (φ : E →+* ℂ) (u : Ω), ‖φ ((w.x u : E) / w.d)‖ ≤ Real.exp V) :
    (retag176 w V).rms ≤ Real.log 2 := by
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
  unfold Win.rms
  simp only [retag176, max_eq_left (neg_nonneg.mpr hv)]
  change Real.log (c + Real.exp (2 * -V) * M) / 2 ≤ Real.log 2
  have hp := hc.1
  have hl := Real.log_le_log (show 0 < c + Real.exp (2 * -V) * M by positivity)
    (show c + Real.exp (2 * -V) * M ≤ 2 * 2 by linarith [hc.2])
  rw [Real.log_mul (by norm_num) (by norm_num)] at hl
  linarith

omit [IsGalois ℚ E] in
omit [NumberField E] [Finite Ω] [Nonempty Ω] in
theorem discountRetag176 (w : Win E A) (V H κ : ℝ) (I : Band) (hv : V ≤ 0) (hk : 0 < κ) :
    (Test.win (retag176 w V) I H).discount κ =
    Test.win (retag176 w V) I (H + max (κ * V / I.lo) (κ * V / I.hi)) := by
  have hl := I.pos
  have hi := I.pos.trans I.lt
  have h : κ * V / I.lo ≤ κ * V / I.hi := by
    rw [div_le_div_iff₀ hl hi]
    exact mul_le_mul_of_nonpos_left I.lt.le (mul_nonpos_of_nonneg_of_nonpos hk.le hv)
  rw [Test.win, Test.discount_run, Cmd.discount, max_eq_right h]
  congr 1
  simp only [retag176, max_eq_left (neg_nonneg.mpr hv)]
  ring

omit [IsGalois ℚ E] in
theorem feeRetag176 (w : Win E A) (V H κ : ℝ) (I : Band) (hv : V ≤ 0) (hk : 0 < κ)
    (he : ∀ (φ : E →+* ℂ) (u : Ω), ‖φ ((w.x u : E) / w.d)‖ ≤ Real.exp V) :
    κ * (Test.win (retag176 w V) I H).fee ≤ κ * w.cut.I.mass * Real.log 5 / I.lo := by
  have hl := I.pos
  have hi := hl.trans I.lt
  have hb := modeRBound176 (div_pos hl hi) ((div_lt_one hi).mpr I.lt)
  rw [Test.win, Test.fee_run, Cmd.fee]
  have h₀ := rmsRetag176 w V hv he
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

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.retag176
#print axioms Erdos366.Skeleton.Neutral.rmsRetag176
#print axioms Erdos366.Skeleton.Neutral.discountRetag176
#print axioms Erdos366.Skeleton.Neutral.feeRetag176
