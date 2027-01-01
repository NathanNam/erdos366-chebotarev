import DilBase
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

open scoped LSeries.notation

theorem reverse_mellin (f : ℝ → ℂ) (z T : ℂ) :
    HasMellin (fun v : ℝ => f v⁻¹) (-z) T ↔ HasMellin f z T := by
  have he := MellinConvergent.comp_rpow (f:=f) (s:=-z) (by norm_num : (-1:ℝ) ≠ 0)
  simp only [Real.rpow_neg_one,Complex.ofReal_neg,Complex.ofReal_one,div_neg,
    div_one,neg_neg] at he
  rw [HasMellin,HasMellin,he,mellin_comp_inv,neg_neg]

/-- Inversion changes the direction of the dilations. The normalized kernels
used for the pulse convolution then apply without a support restriction. -/
theorem dilSeries_mellin {a : ℕ → ℂ} {J : ℝ → ℂ} {z T : ℂ}
    (h0 : a 0 = 0) (ha : LSeriesSummable a z) (hj : HasMellin J z T) :
    HasMellin (dilSeries a J) z (LSeries a z * T) := by
  let f := fun x : ℝ => J x⁻¹
  have hf : HasMellin f (-z) T := (reverse_mellin J z T).mpr hj
  have he : Set.EqOn
      (fun v => ∑' n, LSeries.term a z n * scaleKernel (fun x : ℝ => (x:ℂ)^(-z-1) • f x) n v)
      (fun v : ℝ => (v:ℂ)^(-z-1) • dilSeries a J v⁻¹) (Set.Ioi 0) := by
    intro v hv
    simp_rw [conv_term h0 f z _ hv,smul_eq_mul,dilSeries,f,inv_div,div_eq_mul_inv,tsum_mul_left]
  obtain ⟨hi,hm⟩ := scaled_LSeries ha hf.1
  refine (reverse_mellin _ _ _).mp ⟨hi.congr_fun he measurableSet_Ioi,?_⟩
  exact (setIntegral_congr_fun measurableSet_Ioi he).symm.trans (hm.trans (congrArg _ hf.2))

theorem twist_LSeries (χ : DirichletCharacter ℂ M) :
    twist χ = ↗χ.primitiveCharacter * ↗Λ := by
  funext n
  unfold twist
  rw [mul_comm]
  rfl

theorem twist_summable (χ : DirichletCharacter ℂ M) :
    Summable (fun n : ℕ => ‖twist χ n‖ / (n:ℝ)^2) := by
  have hs : Summable (LSeries.term (twist χ) 2) := by
    rw [twist_LSeries]
    exact χ.primitiveCharacter.LSeriesSummable_twist_vonMangoldt (by norm_num)
  refine hs.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  simp [hn]

theorem series_mellin [NeZero M] (χ : DirichletCharacter ℂ M) {J : ℝ → ℂ} {z T : ℂ}
    (hz : 1 < z.re) (hj : HasMellin J z T) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    HasMellin (dilSeries (twist χ) J) z
      (-(logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) z) * T) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h0 : twist χ 0 = 0 := by simp [twist]
  have ha : LSeriesSummable (twist χ) z := by
    rw [twist_LSeries]
    exact χ.primitiveCharacter.LSeriesSummable_twist_vonMangoldt hz
  have he : -(logDeriv (DirichletCharacter.LFunction χ.primitiveCharacter) z) =
      LSeries (twist χ) z := by
    rw [twist_LSeries,logDeriv_apply,DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hz,
      DirichletCharacter.LFunction_eq_LSeries _ hz,← neg_div]
    exact (χ.primitiveCharacter.LSeries_twist_vonMangoldt_eq hz).symm
  rw [he]
  exact dilSeries_mellin h0 ha hj

theorem series_cont (χ : DirichletCharacter ℂ M) {J : ℝ → ℂ}
    (hc : ContinuousOn J (Set.Ioi 0)) {C : ℝ} (hb : ∀ x : ℝ, 0 < x → ‖J x‖ ≤ C/x^2) :
    ContinuousOn (dilSeries (twist χ) J) (Set.Ioi 0) := by
  have hC : 0 ≤ C := by
    simpa using (norm_nonneg _).trans (hb 1 zero_lt_one)
  apply continuousOn_of_locally_continuousOn
  intro x hx
  have hx' := half_pos (Set.mem_Ioi.mp hx)
  refine ⟨Set.Ioi (x/2),isOpen_Ioi,half_lt_self (Set.mem_Ioi.mp hx),?_⟩
  unfold dilSeries
  refine continuousOn_tsum ?_ ((twist_summable χ).mul_right (C/(x/2)^2)) ?_
  · intro n
    rcases eq_or_ne n 0 with rfl|hn
    · simp [twist,continuousOn_const]
    have hp : 0 < (n:ℝ) := by positivity
    exact continuousOn_const.mul
      (hc.comp (continuousOn_const.mul continuousOn_id) (fun y hy => mul_pos hp hy.1))
  · intro n y hy
    rcases eq_or_ne n 0 with rfl|hn
    · simp [twist]
    have hy' : x/2 < y := hy.2
    have hp : 0 < (n:ℝ) := by positivity
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (hb _ (mul_pos hp hy.1)) (norm_nonneg _)).trans
    have hd := div_le_div_of_nonneg_left hC (pow_pos (mul_pos hp hx') 2)
      (pow_le_pow_left₀ (mul_pos hp hx').le (mul_le_mul_of_nonneg_left hy'.le hp.le) 2)
    exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq (by rw [mul_pow]; ring)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms reverse_mellin
#print axioms dilSeries_mellin
#print axioms twist_LSeries
#print axioms twist_summable
#print axioms series_mellin
#print axioms series_cont
