import DilBalance

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

open FourierTransform
open scoped Real
open Complex (I)
variable [NeZero M]

theorem weighted_line_int {B : ℝ → ℂ} {b η : ℝ} (hi : MellinConvergent B (b:ℂ))
    (he : 0 < η) :
    Integrable (fun t : ℝ => Complex.exp (η*((b:ℂ)+(t:ℂ)*I)^2) *
      mellin B ((b:ℂ)+(t:ℂ)*I)) := by
  have hp : 0 < (↑(4*π^2*η:ℝ):ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hg : Integrable (phase b η) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hp _ _
  have hf := memLp_one_iff_integrable.mpr (right_int hi)
  rw [← integrable_comp_mul_left_iff _ (show -(2*π) ≠ 0 from neg_ne_zero.mpr (by positivity))]
  simp_rw [phase_exp,right_fourier,← Real.fourierTransform_toLp hf]
  exact (hg.const_mul (Complex.exp ((η:ℂ)*(b:ℂ)^2))).mul_bdd
    (Real.Lp.fourierTransform hf.toLp).continuous.aestronglyMeasurable
    (Eventually.of_forall (Real.Lp.fourierTransform hf.toLp).norm_coe_le_norm)

theorem right_int_line (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s))
    {b η : ℝ} (hb : 1 < b) (hu : b < 2) (he : 0 < η) :
    Integrable (fun t : ℝ => Complex.exp (η*((b:ℂ)+(t:ℂ)*I)^2) *
      rightProduct χ d s ((b:ℂ)+(t:ℂ)*I)) := by
  have hi : MellinConvergent (gridB χ d s) (b:ℂ) :=
    (gridB_mellin hm hl χ d s hg hb hu).1
  apply (weighted_line_int hi he).congr
  filter_upwards with t
  rw [(gridB_mellin hm hl χ d s hg (z:=(b:ℂ)+t*I) (by simpa using hb) (by simpa using hu)).2]

theorem left_int_line (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s))
    {η : ℝ} (he : 0 < η) :
    Integrable (fun t : ℝ => Complex.exp ((η:ℂ)*(center t)^2) * leftFactor χ d s t) := by
  have hc : Continuous (fun t => Complex.exp ((η:ℂ)*(center t)^2)) := by
    unfold center
    fun_prop
  exact (left_int hm hl χ d s hg).bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall (left_exp_bound he.le))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms weighted_line_int
#print axioms right_int_line
#print axioms left_int_line
