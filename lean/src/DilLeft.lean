import DilLeftInt

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

open FourierTransform DirichletCharacter
open scoped ComplexConjugate RealInnerProductSpace
variable [NeZero M]

theorem left_exp_bound {η : ℝ} (he : 0 ≤ η) (t : ℝ) :
    ‖Complex.exp ((η:ℂ)*(center t)^2)‖ ≤ Real.exp η := by
  rw [Complex.norm_exp,Real.exp_le_exp]
  simp [center,pow_two,Complex.mul_re,Complex.mul_im]
  nlinarith [mul_nonneg he (sq_nonneg t)]

theorem left_gaussian {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun η : ℝ => ∫ t : ℝ, Complex.exp ((η:ℂ)*(center t)^2) * f t)
      (𝓝[>] 0) (𝓝 (∫ t, f t)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => Real.exp 1 * ‖f t‖) ?_ ?_ (hf.norm.const_mul _) ?_
  · filter_upwards with η
    have hc : Continuous (fun t => Complex.exp ((η:ℂ)*(center t)^2)) := by
      unfold center
      fun_prop
    exact hc.aestronglyMeasurable.mul hf.1
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with η he he'
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((left_exp_bound (Set.mem_Ioi.mp he).le t).trans
        (Real.exp_le_exp.mpr (Set.mem_Iio.mp he').le)) (norm_nonneg _)
  · filter_upwards with t
    have hc : Continuous (fun η : ℝ => Complex.exp ((η:ℂ)*(center t)^2) * f t) := by fun_prop
    simpa using (hc.continuousAt (x:=0)).continuousWithinAt (s:=Set.Ioi 0) |>.tendsto

def leftTerm (χ : DirichletCharacter ℂ M) (d : Pulse M) (s : ℕ → ℝ → Prop) (η : ℝ) :=
  (∫ t : ℝ, Complex.exp ((η:ℂ)*(center t)^2) * leftFactor χ d s t) / ((2*Real.pi:ℝ):ℂ)

def leftLine (d : Pulse M) (s : ℕ → ℝ → Prop) (η : ℝ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ M, (leftTerm χ d s η).re

theorem left_term_limit (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) :
    Tendsto (fun η => (leftTerm χ d s η).re) (𝓝[>] 0)
      (𝓝 (∫ t, orientedFreq χ (tableBit s) (fullPulse d) t)) := by
  have hi := left_int hm hl χ d s hg
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    ((left_gaussian hi).div_const ((2*Real.pi:ℝ):ℂ))
  have hr : (∫ t, (leftFactor χ d s t).re) = (∫ t, leftFactor χ d s t).re := integral_re hi
  rw [Complex.div_ofReal_re,← hr,← integral_div] at h
  exact h

theorem left_limit (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) :
    Tendsto (leftLine d s) (𝓝[>] 0) (𝓝 (orientedValue M (tableBit s) (fullPulse d))) := by
  unfold leftLine orientedValue
  exact tendsto_finsetSum _ fun χ _ => left_term_limit hm hl χ d s hg

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms left_exp_bound
#print axioms left_gaussian
#print axioms leftTerm
#print axioms leftLine
#print axioms left_term_limit
#print axioms left_limit
